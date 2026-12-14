import VerifiedTalmud.Catalog
/-! 46a:17–18. The teaching is cited to set out the dispute between the Rabbis and Rabbi Eliezer ben Yaakov, taken here as the later tanna of that name. After betrothal she is liable to stoning, modeled as no payment; if it was earlier she has a marriage contract of one hundred. -/
namespace Talmud.DefamationAndTheHundredDinars
open Catalog

def paragraph17 : List String := ["מאי", "רבנן", "ומאי", "ר'", "אליעזר", "בן", "יעקב", "דתניא", "כיצד", "הוצאת", "שם", "רע", "בא", "לבית", "דין", "ואמר", "פלוני", "לא", "מצאתי", "לבתך", "בתולים", "אם", "יש", "עדים", "שזינתה", "תחתיו", "יש", "לה", "כתובה", "מנה"]
def paragraph18 : List String := ["אם", "יש", "עדים", "שזינתה", "תחתיו", "יש", "לה", "כתובה", "מנה", "בת", "סקילה", "היא", "הכי", "קאמר", "אם", "יש", "עדים", "שזינתה", "תחתיו", "בסקילה", "זינתה", "מעיקרא", "יש", "לה", "כתובה", "מנה"]

def words : List String := paragraph17 ++ paragraph18
abbrev defamationCase (cameToCourt claimsNoVirginity : Bool) := cameToCourt && claimsNoVirginity
abbrev ketubah (witnesses afterBetrothal : Bool) : Nat := if witnesses && afterBetrothal then 0 else 100

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-yaakov-(ii)» then decide ((words.drop 4).take 3 = ["אליעזר", "בן", "יעקב"]) else
  false

theorem textualCase (c v : Bool) :
    (inPassage «rabbi-eliezer-b-yaakov-(ii)» = true ∧
     (words.drop 12).take 9 = ["בא", "לבית", "דין", "ואמר", "פלוני", "לא", "מצאתי", "לבתך", "בתולים"]) ∧
    (defamationCase c v = true ↔ c = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-yaakov-(ii)» = true ∧
     (words.drop 39).take 3 = ["בת", "סקילה", "היא"] ∧
     (words.drop 50).take 6 = ["זינתה", "מעיקרא", "יש", "לה", "כתובה", "מנה"]) ∧
    (ketubah true true = 0 ∧ ketubah true false = 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DefamationAndTheHundredDinars
