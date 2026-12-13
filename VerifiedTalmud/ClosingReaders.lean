import VerifiedTalmud.Catalog
import VerifiedTalmud.Completion
/-! Menachot 30a:5–9 and Bava Batra 15a:3–8. MODEL:
a cut at k means the second reader starts at k+1. Apply the earlier
result on the two accounts of the last eight verses. An assignment
may return to the original reader outside that block. -/
namespace Talmud.ClosingReaders
open Catalog

open Completion

def divide (p q : Person) (k i : Nat) := if i≤k then p else q

theorem cut (e : Ending) (p q : Person) (k : Nat) :
    reading «rav» e (divide p q k) ↔ p=q ∨ k<5 ∨ 12≤k := by
  rw [one_reader]
  constructor
  · intro h
    by_cases a : k<5
    · exact Or.inr (Or.inl a)
    by_cases b : 12≤k
    · exact Or.inr (Or.inr b)
    have w := h 12 (by decide) (by decide)
    simp [divide,b,Nat.le_of_not_gt a] at w
    exact Or.inl w.symm
  · intro h i lo hi
    unfold divide
    split <;> split <;> grind

theorem alternative (p q : Person) (k : Nat) :
    reading «rav» .successor (divide p q k) ↔ reading «rav» .tears (divide p q k) := by
  rw [cut,cut]

theorem lastEight (e : Ending) (p q : Person) (different : p≠q) (k : Nat) :
    ¬ reading «rav» e (divide p q k) ↔ k ∈ [5,6,7,8,9,10,11] := by
  rw [cut]; simp [different]; omega

theorem writers (e : Ending) (h : reports «rabbi-yehudah-b-ilai» e ∨ reports «rabbi-nehemiyah» e) (k : Nat) :
    hand e 5 = «joshua» ∧ (reading «rav» e (divide «moses» «joshua» k) ↔ k<5 ∨ 12≤k) := by
  constructor
  · rcases h with a|b
    · exact two_reports «rabbi-yehudah-b-ilai» (Or.inl rfl) e a 5 (by decide)
    · exact two_reports «rabbi-nehemiyah» (Or.inr rfl) e b 5 (by decide)
  · rw [cut]; simp +decide

theorem shimon (e : Ending) (h : reports «shimon-bar-yochai» e) (i : Nat)
    (lo : 5≤i) (hi : i≤12) (r : Nat → Person) (u : reading «rav» e r) :
    hand e i = «moses» ∧ writtenInTears e i ∧ r i = r 5 := by
  have v := Completion.shimon e h i lo
  exact ⟨v.1,v.2,(one_reader e r).mp u i lo hi⟩

theorem notWriterRule (e : Ending) (p : Person) :
    reading «rav» e (fun _ => p) := (one_reader ..).mpr (by simp)

end Talmud.ClosingReaders
