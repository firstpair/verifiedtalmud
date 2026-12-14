import VerifiedTalmud.Catalog
/-! 59a:10–11. Restrict to the person awaiting atonement who could then eat the specified sacred food that evening. Set aside the other exceptions in the list. Hold eligibility fixed and vary only whether the date is Passover eve. -/
namespace Talmud.IshmaelLaterOffering
open Catalog

def paragraph10 : List String := ["ואין", "לך", "דבר", "שמתעכב", "אחר", "תמיד", "של", "בין", "הערבים", "אלא", "קטרת", "ונרות", "ופסח", "ומחוסר", "כפורים", "בערב", "הפסח", "שטובל", "שנית", "ואוכל", "את", "פסחו", "לערב"]
def paragraph11 : List String := ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקא", "אומר", "אף", "מחוסר", "כפורים", "בשאר", "ימות", "השנה", "שטובל", "ואוכל", "בקדשים", "לערב"]

def words : List String := paragraph10 ++ paragraph11
abbrev exceptionFor (extended eve eligible : Bool) := eligible && (eve || extended)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 24).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (eve eligible : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 13).take 4 = ["ומחוסר", "כפורים", "בערב", "הפסח"] ∧
     (words.drop 32).take 6 = ["אף", "מחוסר", "כפורים", "בשאר", "ימות", "השנה"]) ∧
    (exceptionFor true eve eligible ≠ exceptionFor false eve eligible ↔ eve = false ∧ eligible = true) := by
  refine ⟨by decide, ?_⟩
  cases eve <;> cases eligible <;> decide

theorem consequence (ext ok : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 38).take 4 = ["שטובל", "ואוכל", "בקדשים", "לערב"]) ∧
    (exceptionFor ext true ok ≠ exceptionFor ext false ok ↔ ext = false ∧ ok = true) := by
  refine ⟨by decide, ?_⟩
  cases ext <;> cases ok <;> decide

end Talmud.IshmaelLaterOffering
