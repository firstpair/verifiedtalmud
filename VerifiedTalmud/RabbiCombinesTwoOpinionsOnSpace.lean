import VerifiedTalmud.Catalog
/-! 33b:1–2. Record the two agreements separately. The local passage explains only Meir’s contribution. Use the arch example from the supplied explanation. Assume the height conditions and enough material for the indicated carving. -/
namespace Talmud.RabbiCombinesTwoOpinionsOnSpace
open Catalog

def paragraph1 : List String := ["ורבי", "סבר", "לה", "כר'", "מאיר", "וסבר", "לה", "כר'", "יהודה"]
def paragraph2 : List String := ["סבר", "לה", "כרבי", "מאיר", "דאמר", "חוקקין", "להשלים"]

def words : List String := paragraph1 ++ paragraph2
abbrev completeWidth (actual available : Nat) := 4 ≤ actual + available
abbrev combined (meir yehuda : Bool) := meir && yehuda

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["ורבי"]) else
  if p = «rabbi-meir» then decide ((words.drop 11).take 2 = ["כרבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["כר'", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["ורבי", "סבר", "לה", "כר'", "מאיר", "וסבר", "לה", "כר'", "יהודה"]) ∧
    (combined a (!a) = false ∧ combined true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w a : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 7 = ["סבר", "לה", "כרבי", "מאיר", "דאמר", "חוקקין", "להשלים"]) ∧
    (completeWidth w a ↔ 4-w ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold completeWidth; omega

end Talmud.RabbiCombinesTwoOpinionsOnSpace
