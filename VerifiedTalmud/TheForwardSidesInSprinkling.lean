import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 39a:1. Abba Mar bar Rav Ashi introduces the example on 38b. The intended and actual directions fall on opposite sides of the forward versus backward distinction, in either order. In the cited case a forward lateral direction counts with the front. This is the distinction used in the question about the priestly blessing. -/
namespace Talmud.TheForwardSidesInSprinkling
open Catalog

def words : List String := ["והזה", "לאחריו", "לאחריו", "הזה", "לפניו", "הזאתו", "פסולה", "לפניו", "והזה", "על", "צדדין", "שבפניו", "הזאתו", "כשרה"]

inductive Aim903 where | straight | forwardSide | behind deriving DecidableEq
open Aim903
abbrev front903 (a : Aim903) := a != behind

def inPassage (p : Person) : Bool :=
  if p = «abba-mar-b-rav-ashi» then decide ((words.drop 0).take 2 = ["והזה", "לאחריו"]) else
  false

theorem textualCase  :
    (inPassage «abba-mar-b-rav-ashi» = true ∧
     (words.drop 0).take 7 = ["והזה", "לאחריו", "לאחריו", "הזה", "לפניו", "הזאתו", "פסולה"]) ∧
    (front903 straight ≠ front903 behind ∧ front903 behind ≠ front903 straight) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Aim903) :
    (inPassage «abba-mar-b-rav-ashi» = true ∧
     (words.drop 7).take 7 = ["לפניו", "והזה", "על", "צדדין", "שבפניו", "הזאתו", "כשרה"]) ∧
    (a ≠ straight ∧ front903 a = front903 straight ↔ a = forwardSide) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheForwardSidesInSprinkling
