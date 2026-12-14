import VerifiedTalmud.Catalog
/-! 28a:1–2. Rabbi Yoḥanan says not, since he sanctified at the start of the service. The first flag is sanctifying for the ashes; the second that the morning belongs to the same service day. Rabbi Asi, citing Rabbi Yoḥanan, explains that it is a complete service. The first flag is a complete service; the second a non-priest. -/
namespace Talmud.LogsArrangedByANonPriest
open Catalog

def paragraph1 : List String := ["והרי", "אברים", "ופדרים", "סוף", "עבודה", "דיממא", "היא", "והרי", "תרומת", "הדשן", "תחילת", "עבודה", "דיממא", "היא", "דא\"ר", "יוחנן", "קדש", "ידיו", "לתרומת", "הדשן", "למחר", "אינו", "צריך", "לקדש", "שכבר", "קדש", "מתחלת", "עבודה", "אלא", "קשיא"]
def paragraph2 : List String := ["אלא", "אי", "אתמר", "הכי", "אתמר", "א\"ר", "אסי", "א\"ר", "יוחנן", "זר", "שסידר", "שני", "גזירי", "עצים", "חייב", "הואיל", "ועבודה", "תמה", "היא"]

def words : List String := paragraph1 ++ paragraph2
abbrev sanctifyAgain (sanctifiedForAshes sameServiceDay : Bool) := !(sanctifiedForAshes && sameServiceDay)
abbrev liable (completeService nonPriest : Bool) := completeService && nonPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["דא\"ר", "יוחנן"]) else
  if p = «rabbi-assi» then decide ((words.drop 35).take 2 = ["א\"ר", "אסי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 16).take 12 = ["קדש", "ידיו", "לתרומת", "הדשן", "למחר", "אינו", "צריך", "לקדש", "שכבר", "קדש", "מתחלת", "עבודה"]) ∧
    (sanctifyAgain true true = false ∧ sanctifyAgain false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (z : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 39).take 10 = ["זר", "שסידר", "שני", "גזירי", "עצים", "חייב", "הואיל", "ועבודה", "תמה", "היא"]) ∧
    (liable true z = z ∧ liable false z = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.LogsArrangedByANonPriest
