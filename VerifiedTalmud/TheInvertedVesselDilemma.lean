import VerifiedTalmud.Catalog
/-! 11a:17. In Mar bar Rav Ashi’s question the handful is inside a depression but the vessel is inverted. The two proposed tests differ about requiring normal placement. The question remains open. They disagree exactly when containment is present and normal placement absent. This identifies the dilemma without selecting a ruling. -/
namespace Talmud.TheInvertedVesselDilemma
open Catalog

def words : List String := ["בעי", "מר", "בר", "רב", "אשי", "הפכיה", "למנא", "ודבקיה", "לקומץ", "בארעיתא", "דמנא", "מאי", "הנחה", "בתוכו", "בעינן", "והאיכא", "או", "דלמא", "כתיקנו", "בעינן", "וליכא", "תיקו:"]

abbrev accepts (properRequired inside proper : Bool) := inside && (!properRequired || proper)

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 1).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 12).take 4 = ["הנחה", "בתוכו", "בעינן", "והאיכא"] ∧
     (words.drop 18).take 4 = ["כתיקנו", "בעינן", "וליכא", "תיקו:"]) ∧
    (accepts false true false = true ∧ accepts true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i p : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 5).take 6 = ["הפכיה", "למנא", "ודבקיה", "לקומץ", "בארעיתא", "דמנא"]) ∧
    ((accepts false i p ≠ accepts true i p) ↔ i = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.TheInvertedVesselDilemma
