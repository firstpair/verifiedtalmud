import VerifiedTalmud.Catalog
/-! 52b:6. Assume the amount removed is included in the total damaged amount. A majority by removal then forces a majority by damage. A disagreement is possible only in the opposite direction. This is a comparison of readings, not a resolution. In integer units, the first qualifying count is one beyond half rounded down. The shortfall formula also handles tissue already over the threshold. -/
namespace Talmud.AshiAndTheTwoMajorityTests
open Catalog

def words : List String := ["ובשר", "החופה", "רוב", "הכרס", "ברובו:", "בעי", "רב", "אשי", "ברוב", "קרוע", "או", "ברוב", "נטול"]

def majority (part whole : Nat) := whole < 2*part

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 6).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (removed damaged total : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 5).take 8 = ["בעי", "רב", "אשי", "ברוב", "קרוע", "או", "ברוב", "נטול"]) ∧
    (removed ≤ damaged → (majority removed total → majority damaged total) ∧ ((majority removed total ↔ majority damaged total) ↔ 2*damaged ≤ total ∨ total < 2*removed)) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

theorem consequence (r k t : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["ובשר", "החופה", "רוב", "הכרס", "ברובו:"] ∧
     (words.drop 8).take 5 = ["ברוב", "קרוע", "או", "ברוב", "נטול"]) ∧
    (majority (r+k) t ↔ t/2+1-r ≤ k) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

end Talmud.AshiAndTheTwoMajorityTests
