import VerifiedTalmud.Catalog
/-! 94b:16. On 95a Rav Yehuda treats the edge of the four-handbreadth beam as descending to seal the opening. With other boundaries intact this removes the breach as an obstacle to carrying. Doubling both numerical measurements preserves exactly the four-handbreadth specification. No ruling about narrower beams is inferred. -/
namespace Talmud.TheFourHandbreadthBeamOverARuin
open Catalog

def words : List String := ["והא", "דאמר", "רב", "יהודה"]

abbrev four321 (width unit : Nat) := width = 4 * unit
abbrev closed321 (intact projectedEdge : Bool) := intact || projectedEdge

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 4 = ["והא", "דאמר", "רב", "יהודה"]) ∧
    (closed321 b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w u : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 3 = ["דאמר", "רב", "יהודה"]) ∧
    (four321 (2*w) (2*u) ↔ four321 w u) := by
  refine ⟨by decide, ?_⟩
  unfold four321
  omega

end Talmud.TheFourHandbreadthBeamOverARuin
