import VerifiedTalmud.Catalog
/-! 18b:1–2, 18b:3–4, 18b:7. The peace offering is prohibited by dedication. An explicit comparison with idolatrous material fails that particular test, while silence is read strictly. The heavenly ban and animal tithe bind. The explicit priestly ban and grain tithe readings do not. With the referent unstated the strict outcome returns. Allow different positions on undertaking uncertainty, illustrated by Rabbi Eliezer’s exclusion of the koy. They can disagree on doubt while agreeing on a definite undertaking. -/
namespace Talmud.ThreeUnspecifiedVows
open Catalog

def paragraph1 : List String := ["מתני׳", "סתם", "נדרים", "להחמיר", "ופירושם", "להקל", "כיצד", "אמר", "הרי", "עלי", "כבשר", "מליח", "כיין", "נסך", "אם", "בשל", "שלמים", "נדר", "אסור"]
def paragraph2 : List String := ["אם", "בשל", "עבודה", "זרה", "נדר", "מותר", "ואם", "סתם", "אסור"]
def paragraph3 : List String := ["הרי", "עלי", "כחרם", "אם", "כחרם", "של", "שמים", "אסור", "ואם", "כחרם", "של", "כהנים", "מותר", "ואם", "סתם", "אסור"]
def paragraph4 : List String := ["הרי", "עלי", "כמעשר", "אם", "כמעשר", "בהמה", "נדר", "אסור", "ואם", "של", "גורן", "מותר", "ואם", "סתם", "אסור"]
def paragraph7 : List String := ["גמ׳", "והתנן", "ספק", "נזירות", "להקל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph7
def context18bp5 : List String := ["הרי", "עלי", "כתרומה", "אם", "כתרומת", "הלשכה", "נדר", "אסור", "ואם", "של", "גורן", "מותר", "ואם", "סתם", "אסור", "דברי", "רבי", "מאיר"]
def context18bp8 : List String := ["אמר", "רבי", "זירא", "לא", "קשיא", "הא", "רבי", "אליעזר", "הא", "רבנן", "דתניא", "המקדיש", "חייתו", "ובהמתו", "הקדיש", "את", "הכוי", "רבי", "אליעזר", "אומר", "לא", "הקדיש", "את", "הכוי"]
def forbids (explained vowed : Bool) := !explained || vowed
def uncertain (acceptsRisk : Bool) (specified : Bool) := acceptsRisk || specified
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context18bp5.drop 15).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rav-zera» then decide ((context18bp8.drop 0).take 3 = ["אמר", "רבי", "זירא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context18bp8.drop 17).take 7 = ["רבי", "אליעזר", "אומר", "לא", "הקדיש", "את", "הכוי"]) else
  false

theorem saltOrWine (target : Bool) :
    ((words.drop 14).take 5 = ["אם", "בשל", "שלמים", "נדר", "אסור"] ∧
     (words.drop 19).take 6 = ["אם", "בשל", "עבודה", "זרה", "נדר", "מותר"]) ∧
    (forbids false target = true ∧ forbids true target = target) := by
  refine ⟨by decide, ?_⟩
  cases target <;> decide

theorem titheAndBan  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 5 = ["אם", "כחרם", "של", "שמים", "אסור"] ∧
     (words.drop 47).take 5 = ["אם", "כמעשר", "בהמה", "נדר", "אסור"]) ∧
    (forbids true true = forbids false false ∧ forbids true false ≠ forbids false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem nazirDoubt (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 60).take 4 = ["והתנן", "ספק", "נזירות", "להקל"]) ∧
    (uncertain a true = true ∧ uncertain a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ThreeUnspecifiedVows
