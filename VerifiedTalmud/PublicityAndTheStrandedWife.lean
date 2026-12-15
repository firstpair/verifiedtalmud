import VerifiedTalmud.Catalog
/-! 33a:7. Adopt the passage’s assumption that three generate notice. Track an unnoticed revocation risking remarriage and a known revocation leaving the wife unable to remarry. Treat knowledge and ignorance at the same decision point as mutually exclusive. -/
namespace Talmud.PublicityAndTheStrandedWife
open Catalog

def words : List String := ["וריש", "לקיש", "אמר", "מפני", "תקנת", "עגונות", "סבר", "לה", "כרב", "ששת", "דאמר", "בפני", "ג'", "ובי", "תלתא", "אית", "להו", "קלא", "ושמעה", "וידעה", "ולא", "מינסבא", "ותקנת", "עגונות", "הוא", "דאיכא"]

abbrev outcomes (publicity revoked : Bool) := (revoked && !publicity, revoked && publicity)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["וריש", "לקיש"]) else
  if p = «rav-sheshet» then decide ((words.drop 8).take 2 = ["כרב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 6 = ["וריש", "לקיש", "אמר", "מפני", "תקנת", "עגונות"] ∧
     (words.drop 8).take 10 = ["כרב", "ששת", "דאמר", "בפני", "ג'", "ובי", "תלתא", "אית", "להו", "קלא"] ∧
     (words.drop 18).take 4 = ["ושמעה", "וידעה", "ולא", "מינסבא"]) ∧
    (outcomes true true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 18).take 8 = ["ושמעה", "וידעה", "ולא", "מינסבא", "ותקנת", "עגונות", "הוא", "דאיכא"]) ∧
    (¬ ((outcomes p r).1 = true ∧ (outcomes p r).2 = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.PublicityAndTheStrandedWife
