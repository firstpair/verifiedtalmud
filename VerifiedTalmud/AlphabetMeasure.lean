import VerifiedTalmud.Catalog
/-! 104a:13. Each flag records whether the alphabetic form is present. The answer pairs an alphabetic lament with a Torah given in the alphabet. The model compares forms only. It does not measure the gravity of either side. -/
namespace Talmud.AlphabetMeasure
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "מפני", "מה", "לקו", "באל\"ף", "בי\"ת", "מפני", "שעברו", "על", "התורה", "שניתנה", "באל\"ף", "בי\"ת"]

abbrev corresponds (sin punishment : Bool) := sin == punishment

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 3 = ["מפני", "מה", "לקו"]) ∧
    (corresponds a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["מפני", "שעברו", "על", "התורה", "שניתנה"]) ∧
    (corresponds a b = corresponds b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AlphabetMeasure
