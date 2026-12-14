import VerifiedTalmud.Catalog
/-! 5a:19–21. The flags record an intention to anoint and an intention to hand the oil to the public. The baraita’s reference to the oil Moses made is not modeled. A true flag denotes incense and a false flag oil. Rava’s statement is cited as an objection to deriving one from the other. -/
namespace Talmud.AnointingOilPurposes
open Catalog

def paragraph19 : List String := ["המפטם", "את", "השמן", "כו':", "ת\"ר", "המפטם", "את", "השמן", "ללמוד", "בו", "למוסרו", "לציבור", "פטור", "לסוך", "חייב", "והסך", "ממנו", "פטור", "לפי", "שאין", "חייבין", "אלא", "על", "סיכת", "שמן", "המשחה", "שעשה", "משה", "בלבד"]
def paragraph20 : List String := ["אמר", "מר", "ללמוד", "בו", "ע\"מ", "למוסרו", "לציבור", "פטור", "מנלן", "אתיא", "מתכונתו", "מן", "במתכונתה", "דקטרת", "וכתיב", "לגבי", "קטרת", "(שמות", "ל,", "לז)", "לא", "תעשו", "לכם", "לכם", "הוא", "דאסור", "אבל", "למוסרו", "לציבור", "פטור", "גבי", "שמן", "נמי", "למוסרו", "לציבור", "פטור"]
def paragraph21 : List String := ["ותיהדר", "קטרת", "ונילף", "משמן", "מה", "שמן", "כי", "מפטם", "לחציין", "פטור", "אף", "קטרת", "נמי", "כי", "מפטם", "לחציין", "פטור", "אלמה", "אמר", "רבא", "קטרת", "שפטמה", "לחציין", "חייב", "שמן", "שפטמו", "לחציין", "פטור"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev oilLiable (anoint forPublic : Bool) := anoint && !forPublic
abbrev halfLiable (incense : Bool) := incense

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 27).take 1 = ["משה"]) else
  if p = «rava» then decide ((words.drop 84).take 1 = ["רבא"]) else
  false

theorem textualCase (a p : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["ללמוד", "בו", "למוסרו", "לציבור", "פטור", "לסוך", "חייב"]) ∧
    (oilLiable a p = true ↔ a = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rava» = true ∧
     (words.drop 85).take 8 = ["קטרת", "שפטמה", "לחציין", "חייב", "שמן", "שפטמו", "לחציין", "פטור"]) ∧
    (halfLiable a ≠ halfLiable b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AnointingOilPurposes
