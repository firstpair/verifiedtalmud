import VerifiedTalmud.Catalog
/-! 39b:1. Rava’s inference from Rav Huna concerns the one continuing the same possession begun in the owner’s minority. Record this particular bar to presumptive ownership. For a continuous period crossing majority, testing only at the end loses every case where the owner was a minor at the beginning. The model does not award title for a new period. -/
namespace Talmud.OccupancyBeginningInMinority
open Catalog

def words : List String := ["ואפילו", "הגדיל"]

def context39ap12 : List String := ["אמר", "רבא", "שמע", "מיניה", "מדרב", "הונא", "אין", "מחזיקין", "בנכסי", "קטן"]
def barred (start majority _finish : Nat) := start < majority
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context39ap12.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-huna» then decide ((context39ap12.drop 4).take 2 = ["מדרב", "הונא"]) else
  false

theorem textualCase (s m f : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 2 = ["ואפילו", "הגדיל"]) ∧
    (((context39ap12.drop 6).take 4 = ["אין", "מחזיקין", "בנכסי", "קטן"]) ∧ (s < m → m ≤ f → barred s m f)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold barred; omega

theorem consequence (s m f : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 2 = ["ואפילו", "הגדיל"]) ∧
    (((context39ap12.drop 6).take 4 = ["אין", "מחזיקין", "בנכסי", "קטן"]) ∧ ((barred s m f ∧ ¬ (f < m)) ↔ s < m ∧ m ≤ f)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold barred; omega

end Talmud.OccupancyBeginningInMinority
