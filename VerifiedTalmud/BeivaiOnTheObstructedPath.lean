import VerifiedTalmud.Catalog
/-! 17b:4. The case concerns a body obstructing the path. An empty list means this particular permission supplies no direction outside the stated case. Represent the unrestricted choice by all four compass directions. -/
namespace Talmud.BeivaiOnTheObstructedPath
open Catalog

def words : List String := ["אמר", "רב", "ביבי", "הכא", "במת", "מוטל", "על", "המיצר", "עסקינן", "מתוך", "שניתנה", "רשות", "לפנותו", "מן", "המיצר", "מפניהו", "לכל", "רוח", "שירצה:"]

inductive Direction where | north | east | south | west deriving DecidableEq
abbrev permitted (obstruction : Bool) : List Direction := if obstruction then [.north,.east,.south,.west] else []

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((words.drop 1).take 2 = ["רב", "ביבי"]) else
  false

theorem textualCase  :
    (inPassage «rav-bivi» = true ∧
     (words.drop 4).take 5 = ["במת", "מוטל", "על", "המיצר", "עסקינן"] ∧
     (words.drop 9).take 6 = ["מתוך", "שניתנה", "רשות", "לפנותו", "מן", "המיצר"]) ∧
    (permitted false = [] ∧ (permitted true).length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-bivi» = true ∧
     (words.drop 15).take 4 = ["מפניהו", "לכל", "רוח", "שירצה:"]) ∧
    (Direction.north ∈ permitted true ∧ Direction.south ∈ permitted true ∧ Direction.east ∈ permitted true ∧ Direction.west ∈ permitted true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeivaiOnTheObstructedPath
