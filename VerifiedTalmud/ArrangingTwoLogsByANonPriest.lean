import VerifiedTalmud.Catalog
/-! 27b:6–7. The first flag marks a daytime service, the second a non-priest performing it. A non-priest who performs a daytime service is liable to death at the hand of Heaven; arranging the logs is such a service. The flags mark a daytime service and one reserved for priests. Rava’s objection assumes that a daytime priestly service requires a lottery and a nighttime service does not. -/
namespace Talmud.ArrangingTwoLogsByANonPriest
open Catalog

def paragraph6 : List String := ["אלא", "כי", "איתמר", "הכי", "איתמר", "א\"ר", "אסי", "א\"ר", "יוחנן", "זר", "שסידר", "שני", "גזירי", "עצים", "חייב", "הואיל", "ועבודת", "יום", "היא", "מתקיף", "לה", "רבא", "אלא", "מעתה", "תיבעי", "פייס", "אשתמיטתיה", "הא", "דתניא", "מי", "שזכה", "בתרומת", "הדשן", "זכה", "בסדור", "מערכה", "ובסדור", "שני", "גזירי", "עצים"]
def paragraph7 : List String := ["למימרא", "דעבודת", "יום", "בעיא", "פייס", "עבודת", "לילה", "לא", "בעיא", "פייס", "והרי", "אברים", "ופדרים", "סוף", "עבודה", "דיממא", "היא", "והרי", "תרומת", "הדשן", "משום", "מעשה", "שהיה"]

def words : List String := paragraph6 ++ paragraph7
abbrev liableDeath (dayService nonPriest : Bool) := dayService && nonPriest
abbrev needsLottery (dayService priestly : Bool) := dayService && priestly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 6).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 3 = ["יוחנן", "זר", "שסידר"]) else
  if p = «rava» then decide ((words.drop 19).take 3 = ["מתקיף", "לה", "רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 4 = ["הואיל", "ועבודת", "יום", "היא"]) ∧
    (liableDeath true true = true ∧ liableDeath false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 45).take 5 = ["עבודת", "לילה", "לא", "בעיא", "פייס"]) ∧
    (needsLottery true true = true ∧ needsLottery false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ArrangingTwoLogsByANonPriest
