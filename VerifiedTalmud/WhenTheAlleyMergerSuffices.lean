import VerifiedTalmud.Catalog
/-! 71b:7. Rav Yosef’s interpretation continues from paragraph 6. The edition calls the first sage Rabbi Eliezer ben Taddai, indexed as Eleazar ben Thaddeus in paragraph 3. He requires the courtyard eiruv. Assume the relevant arrangements are valid. Only an existing merger without a separate courtyard eiruv distinguishes the rulings. -/
namespace Talmud.WhenTheAlleyMergerSuffices
open Catalog

def words : List String := ["דמר", "סבר", "אין", "סומכין", "ומר", "סבר", "סומכין"]

abbrev carry597 (taddai merger courtyard : Bool) := courtyard || (merger && !taddai)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-thaddeus» then decide ((words.drop 0).take 2 = ["דמר", "סבר"]) else
  false

theorem textualCase (m c : Bool) :
    (inPassage «rebbi-eleazar-b-thaddeus» = true ∧
     (words.drop 0).take 4 = ["דמר", "סבר", "אין", "סומכין"]) ∧
    (carry597 true m c = c) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (m c : Bool) :
    (inPassage «rebbi-eleazar-b-thaddeus» = true ∧
     (words.drop 4).take 3 = ["ומר", "סבר", "סומכין"]) ∧
    (carry597 false m c ≠ carry597 true m c ↔ m = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.WhenTheAlleyMergerSuffices
