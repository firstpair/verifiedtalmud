import VerifiedTalmud.Catalog
/-! 27b:4–10. Test coverage of the two adjuncts separately. Attachment and protection of wine are additional considerations in the chain of analogies. Model the suggestion as assigning hide first, then extending to fleece if oxen already supply the hide rule. Leave Yohanan’s challenge open. -/
namespace Talmud.BenBagBagAndTheExtraWord
open Catalog

def paragraph4 : List String := ["א\"ר", "יוחנן", "מאן", "דמתרגם", "לי", "בבקר", "אליבא", "דבן", "בג", "בג", "מובילנא", "מאניה", "אבתריה", "לבי", "מסותא"]
def paragraph5 : List String := ["מאי", "טעמא", "כולהו", "צריכי", "לבר", "מבבקר", "דלא", "צריך", "מאי", "צריכי", "דאי", "כתב", "רחמנא", "בבקר", "הוה", "אמינא", "בקר", "הוא", "דמזדבן", "על", "גב", "עורו", "משום", "דגופיה", "הוא", "אבל", "צאן", "על", "גב", "גיזתה", "דלאו", "גופיה", "הוא", "אימא", "לא"]
def paragraph6 : List String := ["ואי", "כתב", "רחמנא", "בצאן", "על", "גב", "גיזתה", "הוה", "אמינא", "משום", "דמחובר", "בה", "אבל", "יין", "ע\"ג", "קנקנו", "אימא", "לא"]
def paragraph7 : List String := ["ואי", "כתב", "רחמנא", "ביין", "הוה", "אמינא", "משום", "דהיינו", "נטירותיה", "אבל", "תמד", "משהחמיץ", "דקיוהא", "בעלמא", "הוא", "אימא", "לא", "כתב", "רחמנא", "שכר"]
def paragraph8 : List String := ["ואי", "כתב", "רחמנא", "בשכר", "הוה", "אמינא", "מאי", "שכר", "דבילה", "קעילית", "דפירא", "הוא", "אבל", "יין", "על", "גב", "קנקנו", "אימא", "לא"]
def paragraph9 : List String := ["ואי", "כתב", "רחמנא", "יין", "על", "גב", "קנקנו", "דהיינו", "נטירותיה", "אבל", "צאן", "על", "גב", "גיזתה", "אימא", "לא", "כתב", "רחמנא", "צאן", "דאפילו", "על", "גב", "גיזתה"]
def paragraph10 : List String := ["בבקר", "למה", "לי", "וכ\"ת", "אי", "לא", "כתב", "רחמנא", "בבקר", "הוה", "אמינא", "צאן", "על", "גב", "עורה", "אין", "על", "גב", "גיזתה", "לא", "כתב", "רחמנא", "בבקר", "לאתויי", "עורו", "אייתר", "ליה", "צאן", "לאתויי", "גיזתה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev sheepReading (oxExplicit : Bool) := (true, oxExplicit)
abbrev covers (hide fleece : Bool) := hide && fleece

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «yochanan-ben-bag-bag» then decide ((words.drop 7).take 3 = ["דבן", "בג", "בג"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 0).take 10 = ["א\"ר", "יוחנן", "מאן", "דמתרגם", "לי", "בבקר", "אליבא", "דבן", "בג", "בג"] ∧
     (words.drop 40).take 10 = ["אבל", "צאן", "על", "גב", "גיזתה", "דלאו", "גופיה", "הוא", "אימא", "לא"] ∧
     (words.drop 62).take 6 = ["אבל", "יין", "ע\"ג", "קנקנו", "אימא", "לא"]) ∧
    (covers true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 130).take 3 = ["בבקר", "למה", "לי"] ∧
     (words.drop 150).take 10 = ["כתב", "רחמנא", "בבקר", "לאתויי", "עורו", "אייתר", "ליה", "צאן", "לאתויי", "גיזתה"]) ∧
    (sheepReading false = (true,false) ∧ sheepReading true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenBagBagAndTheExtraWord
