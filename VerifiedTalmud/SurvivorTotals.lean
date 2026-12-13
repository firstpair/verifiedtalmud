import VerifiedTalmud.Catalog
/-! Sanhedrin 95b:14. Compare a sum of four numerals and a list with one collective entry. These are two exegetical counts. -/
namespace Talmud.SurvivorTotals
open Catalog

def survivors : List String := ["סנחריב", "ושני", "בניו", "נבוכדנצר", "ונבוזר", "אדן"]
def tradition : List String := ["נבוזר", "אדן", "גמרא"]

def principals := [«sennacherib»,«nebuchadnezzar»,«nebuzaradan»]
def tally (speaker : Person) (n : Nat) :=
  speaker = «rabbi-yehoshua-b-levi» ∧ n = 2+3+4+5 ∨ speaker = «rabbi-yochanan-b-napacha» ∧ n = principals.length + 2
theorem gap (m n : Nat) (h : tally «rabbi-yehoshua-b-levi» m) (k : tally «rabbi-yochanan-b-napacha» n) :
    m = n + 9 ∧ n = 5 := by
  have : «rabbi-yehoshua-b-levi» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [tally,principals,this,Ne.symm this] at h k
  omega
theorem sons (n : Nat) (h : principals.length + n = 5) :
    n = 2 ∧ principals.Nodup ∧ «sennacherib» ∈ principals ∧ «nebuchadnezzar» ∈ principals ∧ «nebuzaradan» ∈ principals := by
  simp [principals] at h
  exact ⟨by omega,by decide⟩
theorem evidence : survivors.drop 4 = ["ונבוזר","אדן"] ∧
    tradition.take 2 = ["נבוזר","אדן"] ∧ tradition.getLast? = some "גמרא" := by decide

end Talmud.SurvivorTotals
