import VerifiedTalmud.Catalog
/-! 30b:12–13. Each witness reports one hair. The Gemara calls this half a matter and half a testimony. Each witness now reports two hairs, in different places. -/
namespace Talmud.TwoHairsTestimony
open Catalog

def paragraph12 : List String := ["מאי", "וכן", "שבבן", "ושבבת", "אילימא", "אחד", "אומר", "אחת", "בגבה", "ואחד", "אומר", "אחת", "בכריסה", "האי", "חצי", "דבר", "וחצי", "עדות", "הוא"]
def paragraph13 : List String := ["אלא", "אחד", "אומר", "שתים", "בגבה", "ואחד", "אומר", "שתים", "בכריסה"]

def words : List String := paragraph12 ++ paragraph13


theorem textualCase (a b : Nat) :
    ((words.drop 5).take 8 = ["אחד", "אומר", "אחת", "בגבה", "ואחד", "אומר", "אחת", "בכריסה"]) ∧
    (a = 1 → b = 1 → a < 2 ∧ b < 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    ((words.drop 20).take 8 = ["אחד", "אומר", "שתים", "בגבה", "ואחד", "אומר", "שתים", "בכריסה"]) ∧
    (a = 2 → b = 2 → 2 ≤ a ∧ 2 ≤ b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoHairsTestimony
