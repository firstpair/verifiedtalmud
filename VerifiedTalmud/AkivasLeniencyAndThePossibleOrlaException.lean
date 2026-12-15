import VerifiedTalmud.Catalog
/-! 36a:21. False denotes the rabbinic tree tithe case. Both formulations permit applying the lenient view abroad there. The hypothetical restriction would withhold the ruling for orla because of its Torah status in the Land. -/
namespace Talmud.AkivasLeniencyAndThePossibleOrlaException
open Catalog

def words : List String := ["ונימא", "הלכה", "כרבי", "עקיבא", "בחוצה", "לארץ", "דכל", "המיקל", "בארץ", "הלכה", "כמותו", "בח\"ל", "אי", "אמר", "הכי", "הוה", "אמינא", "הנ\"מ", "גבי", "מעשר", "אילן", "דבארץ", "גופא", "מדרבנן", "אבל", "גבי", "ערלה", "דבארץ", "מדאורייתא", "אימא", "בח\"ל", "נמי", "נגזור", "קמ\"ל"]

abbrev applyAbroad (restricted orla : Bool) := !(restricted && orla)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 2 = ["כרבי", "עקיבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 7 = ["הנ\"מ", "גבי", "מעשר", "אילן", "דבארץ", "גופא", "מדרבנן"]) ∧
    (applyAbroad r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 24).take 10 = ["אבל", "גבי", "ערלה", "דבארץ", "מדאורייתא", "אימא", "בח\"ל", "נמי", "נגזור", "קמ\"ל"]) ∧
    (applyAbroad true o ≠ applyAbroad false o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AkivasLeniencyAndThePossibleOrlaException
