import VerifiedTalmud.Catalog
/-! 63b:2–5. Let e be the time of the omitted afternoon offering and n the time of the omitted study, with the first earlier. The visitor came for one of them. This identification is an assumption linking the two paragraphs. Rabbi Yoḥanan reads the valley as the depth of the law. -/
namespace Talmud.JoshuaTwoOmissions
open Catalog

def paragraph2 : List String := ["ופליגא", "דר'", "אבא", "בר", "פפא", "דאמר", "ר'", "אבא", "בר", "פפא", "לא", "נענש", "יהושע", "אלא", "בשביל", "שביטל", "את", "ישראל", "לילה", "אחת", "מפריה", "ורביה"]
def paragraph3 : List String := ["שנאמר", "(יהושע", "ה,", "יג)", "ויהי", "בהיות", "יהושע", "ביריחו", "וישא", "עיניו", "וירא", "וגו'", "וכתיב", "ויאמר", "(לו)", "כי", "אני", "שר", "צבא", "ה'", "עתה", "באתי", "וגו'"]
def paragraph4 : List String := ["אמר", "לו", "אמש", "ביטלתם", "תמיד", "של", "בין", "הערבים", "ועכשיו", "ביטלתם", "תלמוד", "תורה", "על", "איזה", "מהן", "באת", "אמר", "לו", "עתה", "באתי"]
def paragraph5 : List String := ["מיד", "(יהושע", "ח,", "יג)", "וילך", "יהושע", "בלילה", "ההוא", "בתוך", "העמק", "ואמר", "רבי", "יוחנן", "מלמד", "שהלך", "בעומקה", "של", "הלכה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba-b-pappa» then decide ((words.drop 2).take 3 = ["אבא", "בר", "פפא"]) else
  if p = «joshua» then decide ((words.drop 12).take 1 = ["יהושע"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 77).take 1 = ["יוחנן"]) else
  false

theorem textualCase (e n d : Nat) :
    (inPassage «rabbi-abba-b-pappa» = true ∧
     inPassage «joshua» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 5 = ["ביטלתם", "תמיד", "של", "בין", "הערבים"] ∧
     (words.drop 54).take 3 = ["ביטלתם", "תלמוד", "תורה"] ∧
     (words.drop 42).take 2 = ["עתה", "באתי"]) ∧
    (e < n → (d = e ∨ d = n) → (e < d ↔ d = n)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n m : Nat) :
    (inPassage «rabbi-abba-b-pappa» = true ∧
     inPassage «joshua» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 4 = ["לילה", "אחת", "מפריה", "ורביה"] ∧
     (words.drop 69).take 6 = ["וילך", "יהושע", "בלילה", "ההוא", "בתוך", "העמק"]) ∧
    (n = 1 → m = n → m = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.JoshuaTwoOmissions
