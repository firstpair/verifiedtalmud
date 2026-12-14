import VerifiedTalmud.Catalog
/-! 11b:7–8. Count one of oil and one of honey. The flags record being swallowed by the ground and sprouting afterwards. -/
namespace Talmud.InfantsBeneathTheField
open Catalog

def paragraph7 : List String := ["והקב\"ה", "שולח", "משמי", "מרום", "מי", "שמנקיר", "ומשפיר", "אותן", "כחיה", "זו", "שמשפרת", "את", "הולד", "שנאמר", "(יחזקאל", "טז,", "ד)", "ומולדותיך", "ביום", "הולדת", "אותך", "לא", "כרת", "שרך", "ובמים", "לא", "רחצת", "למשעי", "וגו'", "ומלקט", "להן", "שני", "עגולין", "אחד", "של", "שמן", "ואחד", "של", "דבש", "שנאמר", "(דברים", "לב,", "יג)", "ויניקהו", "דבש", "מסלע", "ושמן", "וגו'"]
def paragraph8 : List String := ["וכיון", "שמכירין", "בהן", "מצרים", "באין", "להורגן", "ונעשה", "להם", "נס", "ונבלעין", "בקרקע", "ומביאין", "שוורים", "וחורשין", "על", "גבן", "שנאמר", "(תהלים", "קכט,", "ג)", "על", "גבי", "חרשו", "חורשים", "וגו", "לאחר", "שהולכין", "היו", "מבצבצין", "ויוצאין", "כעשב", "השדה", "שנאמר", "(יחזקאל", "טז,", "ז)", "רבבה", "כצמח", "השדה", "נתתיך"]

def words : List String := paragraph7 ++ paragraph8
abbrev visible (swallowed emerged : Bool) := !swallowed || emerged

theorem textualCase (o h : Nat) :
    ((words.drop 31).take 8 = ["שני", "עגולין", "אחד", "של", "שמן", "ואחד", "של", "דבש"]) ∧
    (o = 1 → h = 1 → o + h = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    ((words.drop 57).take 2 = ["ונבלעין", "בקרקע"] ∧
     (words.drop 76).take 4 = ["מבצבצין", "ויוצאין", "כעשב", "השדה"]) ∧
    (visible true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.InfantsBeneathTheField
