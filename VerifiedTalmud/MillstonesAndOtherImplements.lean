import VerifiedTalmud.Catalog
/-! 115b:1. For Rav Yehuda count the two named stones separately and allow one other covered food implement. The general phrase adds a count for that other implement. Rav Huna adds one collective count when either stone is seized, even when both are taken. Rav Yehuda reserves that clause for other utensils. -/
namespace Talmud.MillstonesAndOtherImplements
open Catalog

def words : List String := ["לשאר", "דברים", "הוא", "דאתא"]

def context115ap17 : List String := ["ורב", "יהודה", "אמר", "חבל", "ריחים", "לוקה", "אחת", "ורכב", "לוקה", "אחת", "ריחים", "ורכב", "לוקה", "שתים", "כי", "נפש", "הוא", "חובל"]
def context115ap16 : List String := ["גמ׳", "אמר", "רב", "הונא", "חבל", "ריחים", "לוקה", "שתים", "משום", "ריחים", "ומשום", "כי", "נפש", "הוא", "חובל", "ריחים", "ורכב", "לוקה", "שלש", "משום", "ריחים", "ורכב", "ומשום", "כי", "נפש", "הוא", "חובל"]
def sets (lower upper other : Bool) := lower.toNat + upper.toNat + other.toNat
def cumulative (l u : Bool) := sets l u (l || u)
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context115ap17.drop 0).take 2 = ["ורב", "יהודה"]) else
  if p = «rav-huna» then decide ((context115ap16.drop 1).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (l u : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 4 = ["לשאר", "דברים", "הוא", "דאתא"]) ∧
    (((context115ap17.drop 10).take 8 = ["ריחים", "ורכב", "לוקה", "שתים", "כי", "נפש", "הוא", "חובל"]) ∧ (sets l u true = sets l u false + 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> cases u <;> decide

theorem consequence (l u : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 4 = ["לשאר", "דברים", "הוא", "דאתא"]) ∧
    (((context115ap17.drop 10).take 8 = ["ריחים", "ורכב", "לוקה", "שתים", "כי", "נפש", "הוא", "חובל"]) ∧ (cumulative l u = sets l u false + (l || u).toNat ∧ (cumulative l u ≠ sets l u false ↔ (l || u) = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> cases u <;> decide

end Talmud.MillstonesAndOtherImplements
