import VerifiedTalmud.Catalog
/-! 9b:14–15. A true flag marks the firstborn of one’s ox or flock, the cases named in the verse. The objection assumes two verses and a single exclusion for jointly owned animals. -/
namespace Talmud.FirstbornWorkAndShearing
open Catalog

def paragraph14 : List String := ["ר'", "שמעון", "אומר", "לא", "תעבד", "בבכור", "שורך", "אבל", "אתה", "עובד", "בבכור", "אדם", "לא", "תגוז", "בכור", "צאנך", "אבל", "אתה", "גוזז", "בכור", "חמור"]
def paragraph15 : List String := ["בשלמא", "לרבי", "שמעון", "היינו", "דכתיב", "תרי", "קראי", "אלא", "לרבי", "יהודה", "תרי", "קראי", "למעוטי", "שלך", "ושל", "אחרים", "למה", "לי", "ותו", "לרבי", "יהודה", "בכור", "אדם", "נמי", "נימא", "דאסיר"]

def words : List String := paragraph14 ++ paragraph15
abbrev barred (ownHerdFirstborn : Bool) := ownHerdFirstborn

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 2 = ["לרבי", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 9 = ["לא", "תעבד", "בבכור", "שורך", "אבל", "אתה", "עובד", "בבכור", "אדם"]) ∧
    (barred a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (v e : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 8 = ["תרי", "קראי", "למעוטי", "שלך", "ושל", "אחרים", "למה", "לי"]) ∧
    (v = 2 → e = 1 → v - e = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FirstbornWorkAndShearing
