import VerifiedTalmud.Catalog
/-! 5a:20. The baraita hears a plea to walk in the statutes. Its interpretation of “if” is local to this verse. The Psalm asks the people to listen and Isaiah speaks of heeding commandments. Each of the three clauses has its own wording. -/
namespace Talmud.SupplicationParallels
open Catalog

def words : List String := ["תנו", "רבנן", "(ויקרא", "כו,", "ג)", "אם", "בחקתי", "תלכו", "אין", "אם", "אלא", "לשון", "תחנונים", "וכן", "הוא", "אומר", "(תהלים", "פא,", "יד)", "לו", "עמי", "שומע", "לי", "[וגו']", "כמעט", "אויביהם", "אכניע", "ואומר", "(ישעיהו", "מח,", "יח)", "לו", "הקשבת", "למצותי", "ויהי", "כנהר", "שלומך", "וגו'", "ויהי", "כחול", "זרעך", "וצאצאי", "מעיך", "וגו'"]

inductive Passage where
  | leviticus | psalms | isaiah
  deriving DecidableEq
inductive Request where
  | walkInStatutes | listenToMe | heedCommands
  deriving DecidableEq
def assign : Passage → Request
  | .leviticus => .walkInStatutes
  | .psalms => .listenToMe
  | .isaiah => .heedCommands

theorem textualCase  :
    ((words.drop 5).take 8 = ["אם", "בחקתי", "תלכו", "אין", "אם", "אלא", "לשון", "תחנונים"]) ∧
    (assign .leviticus = .walkInStatutes) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x y : Passage) :
    ((words.drop 19).take 4 = ["לו", "עמי", "שומע", "לי"] ∧
     (words.drop 31).take 3 = ["לו", "הקשבת", "למצותי"]) ∧
    ((assign .psalms = .listenToMe ∧ assign .isaiah = .heedCommands) ∧ (assign x = assign y ↔ x = y)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.SupplicationParallels
