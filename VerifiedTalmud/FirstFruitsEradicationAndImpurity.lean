import VerifiedTalmud.Catalog
/-! 73b:4–5. The first flag says the produce is first fruits, the second selects Rabbi Shimon’s view. Rabbi Shimon does not juxtapose first fruits with second tithe and so exempts them; the Rabbis require eradication. Rabbi Shimon of the baraita is taken to be Rabbi Shimon bar Yoḥai, the usual referent of the unqualified name. The flags record that the person is impure and that the tithe is impure. Either kind of impurity forbids consuming it, whether by eating or by burning. -/
namespace Talmud.FirstFruitsEradicationAndImpurity
open Catalog

def paragraph4 : List String := ["וחייבין", "בביעור", "ור\"ש", "פוטר", "מר", "מקיש", "ומר", "לא", "מקיש"]
def paragraph5 : List String := ["ואסור", "לבער", "מהן", "בטומאה", "ואוכלן", "בטומאת", "עצמן", "לוקה", "מנלן", "דתניא", "ר'", "שמעון", "אומר", "(דברים", "כו,", "יד)", "לא", "בערתי", "ממנו", "בטמא", "בין", "שאני", "טמא", "והוא", "טהור", "בין", "שאני", "טהור", "והוא", "טמא"]

def words : List String := paragraph4 ++ paragraph5
abbrev eradicationRequired (isFirstFruits shimonView : Bool) := !(isFirstFruits && shimonView)
abbrev burningForbidden (eaterImpure produceImpure : Bool) := eaterImpure || produceImpure

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 4 = ["דתניא", "ר'", "שמעון", "אומר"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 7 = ["ור\"ש", "פוטר", "מר", "מקיש", "ומר", "לא", "מקיש"]) ∧
    (eradicationRequired f s = false ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (e p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 5 = ["בין", "שאני", "טמא", "והוא", "טהור"]) ∧
    (burningForbidden e p = true ↔ e = true ∨ p = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

end Talmud.FirstFruitsEradicationAndImpurity
