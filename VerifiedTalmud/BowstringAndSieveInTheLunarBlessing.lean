import VerifiedTalmud.Catalog
/-! 42a:1. The aligned explanation supplies seven days for the bowstring and sixteen for the sieve. Compare elapsed days at the two cutoffs. The calculation marks attainment of the two shapes using the stated day counts. It leaves endpoint practice outside the model. -/
namespace Talmud.BowstringAndSieveInTheLunarBlessing
open Catalog

def words : List String := ["ותרוייהו", "כר'", "יוחנן", "סבירא", "להו", "הא", "למיהוי", "כי", "יתרא", "הא", "למיהוי", "כי", "נפיא"]

abbrev cutoff (sieve : Bool) : Nat := if sieve then 16 else 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["כר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["ותרוייהו", "כר'", "יוחנן", "סבירא", "להו"] ∧
     (words.drop 5).take 8 = ["הא", "למיהוי", "כי", "יתרא", "הא", "למיהוי", "כי", "נפיא"]) ∧
    (cutoff true - cutoff false = 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 8 = ["הא", "למיהוי", "כי", "יתרא", "הא", "למיהוי", "כי", "נפיא"]) ∧
    ((cutoff false ≤ d ∧ d < cutoff true) ↔ (7 ≤ d ∧ d ≤ 15)) := by
  refine ⟨by decide, ?_⟩
  simp [cutoff] <;> omega

end Talmud.BowstringAndSieveInTheLunarBlessing
