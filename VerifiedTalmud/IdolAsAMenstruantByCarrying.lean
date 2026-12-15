import VerifiedTalmud.Catalog
/-! 47b:2–3. Like a creeping animal, by touch. The first flag is an idolatrous item; the second that it was touched. Rabbi Akiva compares idolatry to a menstruating woman, so it also transmits impurity by carrying. The first flag is Rabbi Akiva’s view; the second an idolatrous item. -/
namespace Talmud.IdolAsAMenstruantByCarrying
open Catalog

def paragraph2 : List String := ["אבניו", "עציו", "ועפרו", "מטמאין", "כשרץ", "שנאמר", "(דברים", "ז,", "כו)", "שקץ", "תשקצנו"]
def paragraph3 : List String := ["ר\"ע", "אומר", "כנדה", "שנאמר", "(ישעיהו", "ל,", "כב)", "תזרם", "כמו", "דוה", "צא", "תאמר", "לו", "מה", "נדה", "מטמאה", "במשא", "אף", "עבודת", "כוכבים", "מטמאה", "במשא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev impureByCarrying (akiva idolItem : Bool) : Bool := akiva && idolItem
abbrev likeCreepingThing (idolItem touched : Bool) : Bool := idolItem && touched

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 11).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["אבניו", "עציו", "ועפרו", "מטמאין", "כשרץ"]) ∧
    (likeCreepingThing true true = true ∧ likeCreepingThing i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 24).take 7 = ["מה", "נדה", "מטמאה", "במשא", "אף", "עבודת", "כוכבים"]) ∧
    (impureByCarrying true true = true ∧ impureByCarrying false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IdolAsAMenstruantByCarrying
