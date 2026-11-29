import OMAStatements.S_oeis_a065105
import Mathlib

namespace OMA.A065105Disproof
open OMA.S_oeis_a065105

def S : List ℕ := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 18, 20, 21, 24, 25, 26, 27, 30, 32,
  34, 36, 39, 40, 42, 45, 48, 50, 52, 54, 55, 60, 63, 64, 65]

def F : List ℕ := [0, 1, 2, 3, 5, 8, 13, 21, 34, 55]

lemma fib_small (k : ℕ) (h : Nat.fib k ≤ 66) : Nat.fib k ∈ F := by
  have hk : k < 11 := by
    by_contra hc
    have := Nat.fib_mono (show 11 ≤ k by omega)
    have h12 : Nat.fib 11 = 89 := by decide
    omega
  interval_cases k <;> decide

lemma closed : ∀ f ∈ F, ∀ s ∈ S, f * s ≤ 66 → f * s = 0 ∨ f * s ∈ S := by decide

lemma prod_mem (l : List ℕ) (hl : ∀ f ∈ l, ∃ k : ℕ, Nat.fib k = f) (h : l.prod ≤ 66) :
    l.prod = 0 ∨ l.prod ∈ S := by
  induction l with
  | nil => right; decide
  | cons f t ih =>
    rw [List.prod_cons] at h ⊢
    have ht : ∀ g ∈ t, ∃ k : ℕ, Nat.fib k = g := fun g hg => hl g (List.mem_cons_of_mem _ hg)
    obtain ⟨k, hk⟩ := hl f List.mem_cons_self
    rcases Nat.eq_zero_or_pos f with h0 | hf
    · left; simp [h0]
    rcases Nat.eq_zero_or_pos t.prod with h0 | htp
    · left; simp [h0]
    have h1 : t.prod ≤ 66 := le_trans (Nat.le_mul_of_pos_left _ hf) h
    have h2 : f ≤ 66 := le_trans (Nat.le_mul_of_pos_right _ htp) h
    rcases ih ht h1 with h3 | h3
    · omega
    exact closed f (hk ▸ fib_small k (hk ▸ h2)) _ h3 h

lemma decomp : ∀ m ∈ S, m = 1 ∨ ∃ f ∈ F, f ≠ 1 ∧ 0 < f ∧ f ∣ m ∧ m / f ∈ S := by decide

lemma F_fib : ∀ f ∈ F, ∃ k < 11, Nat.fib k = f := by decide

lemma S_pos : ∀ x ∈ S, 0 < x := by decide

lemma mem_S_fp : ∀ m, m ∈ S → IsFibProduct m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases decomp m hm with h | ⟨f, hf, hf1, hf0, hd, hs⟩
    · subst h; exact ⟨[], by simp, rfl⟩
    · have hpos : 0 < m := S_pos m hm
      have hlt : m / f < m := Nat.div_lt_self hpos (by omega)
      obtain ⟨l, hl, hp⟩ := ih _ hlt hs
      obtain ⟨k, -, hk⟩ := F_fib f hf
      refine ⟨f :: l, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨k, hk⟩
        · exact hl g hg
      · rw [List.prod_cons, hp, Nat.mul_div_cancel' hd]

lemma char (m : ℕ) (hm : m ≤ 66) :
    (0 < m ∧ ¬ IsFibProduct m) ↔ (0 < m ∧ m ∉ S) := by
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun hs => h (mem_S_fp m hs)⟩
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_⟩
    rintro ⟨l, hl, hp⟩
    rcases prod_mem l hl (hp ▸ hm) with h1 | h1
    · omega
    · exact h (hp ▸ h1)

lemma count_eq (n : ℕ) (hn : n ≤ 67) [DecidablePred (fun m => 0 < m ∧ ¬ IsFibProduct m)] :
    Nat.count (fun m => 0 < m ∧ ¬ IsFibProduct m) n =
      Nat.count (fun m => 0 < m ∧ m ∉ S) n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro x hx
  rw [Finset.mem_range] at hx
  exact char x (by omega)

theorem a28 : a 28 = 62 := by
  classical
  have hp : (fun m => 0 < m ∧ ¬ IsFibProduct m) 62 := (char 62 (by norm_num)).2 (by decide)
  have h := Nat.nth_count (p := fun m => 0 < m ∧ ¬ IsFibProduct m) hp
  rw [count_eq 62 (by norm_num)] at h
  have hc : Nat.count (fun m => 0 < m ∧ m ∉ S) 62 = 27 := by decide
  rw [hc] at h
  simpa [a] using h

theorem a29 : a 29 = 66 := by
  classical
  have hp : (fun m => 0 < m ∧ ¬ IsFibProduct m) 66 := (char 66 (by norm_num)).2 (by decide)
  have h := Nat.nth_count (p := fun m => 0 < m ∧ ¬ IsFibProduct m) hp
  rw [count_eq 66 (by norm_num)] at h
  have hc : Nat.count (fun m => 0 < m ∧ m ∉ S) 66 = 28 := by decide
  rw [hc] at h
  simpa [a] using h

end OMA.A065105Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a065105.main) := by
  intro h
  have := h.2 28 (by norm_num)
  rw [OMA.A065105Disproof.a28, OMA.A065105Disproof.a29] at this
  norm_num at this
