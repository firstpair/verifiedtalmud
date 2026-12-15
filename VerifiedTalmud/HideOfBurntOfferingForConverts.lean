import VerifiedTalmud.Catalog
/-! 103a:18–20. Owner 0 is a born Jewish man, 1 a convert, 2 a woman, 3 a slave; the flag marks an offering disqualified by intent beyond its time or place. “The hide of the burnt offering” includes every owner, so a convert’s valid offering gives its hide to the priests. “A man’s burnt offering” means one that counted for a man: one slaughtered with intent beyond its time or place gives the priests no hide, whoever brought it. -/
namespace Talmud.HideOfBurntOfferingForConverts
open Catalog

def paragraph18 : List String := ["תנו", "רבנן", "עולת", "איש", "אין", "לי", "אלא", "עולת", "איש", "עולת", "גרים", "נשים", "ועבדים", "מנין", "ת\"ל", "עור", "העולה", "ריבה"]
def paragraph19 : List String := ["אם", "כן", "מה", "תלמוד", "לומר", "עולת", "איש", "עולה", "שעלתה", "לאיש", "פרט", "לשנשחטה", "חוץ", "לזמנה", "וחוץ", "למקומה", "שלא", "יהו", "הכהנים", "זכאין", "בעורה"]
def paragraph20 : List String := ["יכול", "שאני", "מרבה", "שנשחטה", "שלא", "לשמה", "הואיל", "ולא", "עלתה", "לבעלים"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev hideToPriests (ownerKind : Nat) (disqualified : Bool) : Bool := decide (ownerKind ≤ 3) && !disqualified

theorem textualCase (d : Bool) :
    ((words.drop 9).take 5 = ["עולת", "גרים", "נשים", "ועבדים", "מנין"]) ∧
    (hideToPriests 1 d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (k : Nat) :
    ((words.drop 28).take 6 = ["פרט", "לשנשחטה", "חוץ", "לזמנה", "וחוץ", "למקומה"]) ∧
    (hideToPriests k true = false) := by
  refine ⟨by decide, ?_⟩
  simp [hideToPriests]

end Talmud.HideOfBurntOfferingForConverts
