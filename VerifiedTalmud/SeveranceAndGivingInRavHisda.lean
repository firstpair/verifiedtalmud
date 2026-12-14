import VerifiedTalmud.Catalog
/-! 7a:11–12. The first flag marks that the husband can pull the bill back by the string; the second that the bill is in her hand. The first flag marks a divorce; the others mark severance and giving. A garment still held at one end is given but not severed: enough for acquisition, not for divorce. -/
namespace Talmud.SeveranceAndGivingInRavHisda
open Catalog

def paragraph11 : List String := ["ומאי", "שנא", "מדרב", "חסדא", "דאמר", "רב", "חסדא", "גט", "בידה", "ומשיחה", "בידו", "אם", "יכול", "לנתקו", "ולהביאו", "אצלו", "אינה", "מגורשת", "ואם", "לאו", "מגורשת"]
def paragraph12 : List String := ["התם", "כריתות", "בעינן", "וליכא", "הכא", "נתינה", "בעינן", "והא", "איכא"]

def words : List String := paragraph11 ++ paragraph12
abbrev divorced (canPullBack inHerHand : Bool) := inHerHand && !canPullBack
abbrev effective (isDivorce severed handed : Bool) := if isDivorce then severed else handed

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 3 = ["מדרב", "חסדא", "דאמר"]) else
  false

theorem textualCase (c h : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 11).take 10 = ["אם", "יכול", "לנתקו", "ולהביאו", "אצלו", "אינה", "מגורשת", "ואם", "לאו", "מגורשת"]) ∧
    (divorced c h = true ↔ (h = true ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

theorem consequence (s g : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 21).take 9 = ["התם", "כריתות", "בעינן", "וליכא", "הכא", "נתינה", "בעינן", "והא", "איכא"]) ∧
    (effective true false g = false ∧ effective false s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.SeveranceAndGivingInRavHisda
