import VerifiedTalmud.Catalog
/-! 93a:12–13. The first flag marks placing of hands, the second the offering brought. Placing hands is a remnant of the mitzva, so the offering atones without it. The flags mark slaughter in the place of leaning and immediately after it; both are required. -/
namespace Talmud.PlacingHandsAndSlaughterAtOnce
open Catalog

def paragraph12 : List String := ["וסמיכה", "שירי", "מצוה"]
def paragraph13 : List String := ["על", "הראש", "בב'", "ידים", "ובמקום", "שסומכין", "שוחטין", "ותכף", "לסמיכה", "שחיטה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev atoned (leaned offered : Bool) : Bool := offered
abbrev slaughterFollows (samePlace immediately : Bool) : Bool := samePlace && immediately

theorem textualCase (l : Bool) :
    ((words.drop 0).take 3 = ["וסמיכה", "שירי", "מצוה"]) ∧
    (atoned false true = true ∧ atoned l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p i : Bool) :
    ((words.drop 7).take 6 = ["ובמקום", "שסומכין", "שוחטין", "ותכף", "לסמיכה", "שחיטה:"]) ∧
    (slaughterFollows true true = true ∧ slaughterFollows p false = false ∧ slaughterFollows false i = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

end Talmud.PlacingHandsAndSlaughterAtOnce
