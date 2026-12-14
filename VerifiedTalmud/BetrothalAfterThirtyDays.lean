import VerifiedTalmud.Catalog
/-! 19b:3–4. The flag records that the first man said from now and after thirty days. The flag records that enough of the day remains for work worth a peruta. -/
namespace Talmud.BetrothalAfterThirtyDays
open Catalog

def paragraph3 : List String := ["משל", "לאומר", "לאשה", "התקדשי", "לי", "מעכשיו", "לאחר", "שלשים", "יום", "ובא", "אחר", "וקידשה", "בתוך", "שלשים", "יום", "שמקודשת", "לראשון", "משל", "למאן"]
def paragraph4 : List String := ["אילימא", "משל", "לרבי", "יוסי", "ברבי", "יהודה", "הא", "אם", "יש", "שהות", "ביום", "כדי", "לעשות", "עמו", "שוה", "פרוטה", "מקודשת", "ואם", "לאו", "לא"]

def words : List String := paragraph3 ++ paragraph4
abbrev toFirst (fromNow : Bool) := fromNow
abbrev betrothed (timeLeft : Bool) := timeLeft

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 22).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 3).take 14 = ["התקדשי", "לי", "מעכשיו", "לאחר", "שלשים", "יום", "ובא", "אחר", "וקידשה", "בתוך", "שלשים", "יום", "שמקודשת", "לראשון"]) ∧
    (toFirst n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 26).take 13 = ["אם", "יש", "שהות", "ביום", "כדי", "לעשות", "עמו", "שוה", "פרוטה", "מקודשת", "ואם", "לאו", "לא"]) ∧
    (betrothed t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BetrothalAfterThirtyDays
