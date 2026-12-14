import VerifiedTalmud.Catalog
/-! 170a:12. w is the value of the garment and h half of it. Each swears he owns no less than half, and each takes half. The flags mark that both hold it and that both claim to have found it. Then each swears and they divide. -/
namespace Talmud.TwoHoldingAGarment
open Catalog

def words : List String := ["והוינן", "בה", "ולית", "ליה", "לרבי", "הא", "דתנן", "שנים", "אוחזין", "בטלית", "זה", "אומר", "אני", "מצאתיה", "וזה", "אומר", "אני", "מצאתיה", "זה", "ישבע", "שאין", "לו", "בה", "פחות", "מחציה", "וזה", "ישבע", "שאין", "לו", "בה", "פחות", "מחציה", "ויחלוקו"]

abbrev share (whole : Nat) : Nat := whole / 2
abbrev divide (bothHold bothClaimFound : Bool) : Bool := bothHold && bothClaimFound

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 3 = ["ולית", "ליה", "לרבי"]) else
  false

theorem textualCase (w h : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 18).take 7 = ["זה", "ישבע", "שאין", "לו", "בה", "פחות", "מחציה"]) ∧
    (w = 2 * h → share w = h) := by
  refine ⟨by decide, ?_⟩
  unfold share
  omega

theorem consequence (f h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 7).take 3 = ["שנים", "אוחזין", "בטלית"]) ∧
    (divide true true = true ∧ divide false f = false ∧ divide h false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

end Talmud.TwoHoldingAGarment
