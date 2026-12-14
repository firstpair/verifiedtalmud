import VerifiedTalmud.Catalog
/-! 38b:12. The flags mark strings that can be knotted as they are and strings that could be knotted if they were thin. If the needed measure is met by thin strings, it is met by thicker ones, whose mitzva is more recognizable. -/
namespace Talmud.ThickStringsThatDoNotKnot
open Catalog

def words : List String := ["בעי", "רב", "אשי", "אלימי", "דלא", "מיענבי", "ואי", "הוו", "קטיני", "מיענבי", "מאי", "אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "כל", "שכן", "דמינכר", "מצותייהו"]

abbrev longEnough (knotsAsIs wouldKnotIfThin : Bool) := knotsAsIs || wouldKnotIfThin

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["בעי", "רב", "אשי"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 13).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  false

theorem textualCase (k w : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 3).take 8 = ["אלימי", "דלא", "מיענבי", "ואי", "הוו", "קטיני", "מיענבי", "מאי"]) ∧
    (longEnough k w = false ↔ (k = false ∧ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases w <;> decide

theorem consequence (thin thick needed : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 19).take 4 = ["כל", "שכן", "דמינכר", "מצותייהו"]) ∧
    (thin < thick → needed ≤ thin → needed ≤ thick) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThickStringsThatDoNotKnot
