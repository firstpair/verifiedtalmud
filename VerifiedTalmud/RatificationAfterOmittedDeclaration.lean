import VerifiedTalmud.Catalog
/-! 5a:14–17. For an omitted declaration, model the specific defense under Rabbah after the scribes learned and the woman remarried. False outside that setting makes no ruling. Compare retention with automatic separation, represented by false, holding both qualifications fixed. -/
namespace Talmud.RatificationAfterOmittedDeclaration
open Catalog

def paragraph14 : List String := ["ת\"ש", "המביא", "גט", "ממדינת", "הים", "ונתנו", "לה", "ולא", "אמר", "לה", "בפ\"נ", "ובפ\"נ", "אם", "נתקיים", "בחותמיו", "כשר", "ואם", "לאו", "פסול", "הוי", "לא", "הוצרכו", "לומר", "בפ\"נ", "ובפ\"נ", "להחמיר", "עליה", "אלא", "להקל", "עליה"]
def paragraph15 : List String := ["לרבא", "ניחא", "לרבה", "קשיא", "הכא", "במאי", "עסקינן", "לאחר", "שלמדו"]
def paragraph16 : List String := ["והאמרת", "גזירה", "שמא", "יחזור", "הדבר", "לקלקולו", "כשניסת", "אי", "הכי", "הוי", "לא", "הוצרכו", "לומר", "בפ\"נ", "ובפני", "נחתם", "להחמיר", "עליה", "אלא", "להקל", "עליה", "משום", "דניסת", "הוא"]
def paragraph17 : List String := ["הכי", "קאמר", "וכי", "תימא", "להחמיר", "עלה", "ולפקה", "הוי", "לא", "הוצרכו", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "להחמיר", "עליה", "אלא", "להקל", "עליה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev retained (signatures learned remarried : Bool) := signatures && learned && remarried

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 30).take 1 = ["לרבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 32).take 1 = ["לרבה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 7 = ["אם", "נתקיים", "בחותמיו", "כשר", "ואם", "לאו", "פסול"] ∧
     (words.drop 30).take 4 = ["לרבא", "ניחא", "לרבה", "קשיא"] ∧
     (words.drop 37).take 2 = ["לאחר", "שלמדו"] ∧
     (words.drop 45).take 1 = ["כשניסת"]) ∧
    (retained s true true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 45).take 1 = ["כשניסת"] ∧
     (words.drop 65).take 5 = ["וכי", "תימא", "להחמיר", "עלה", "ולפקה"] ∧
     (words.drop 74).take 9 = ["בפני", "נכתב", "ובפני", "נחתם", "להחמיר", "עליה", "אלא", "להקל", "עליה"]) ∧
    (retained s true true ≠ false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RatificationAfterOmittedDeclaration
