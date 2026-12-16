import VerifiedTalmud.Catalog
/-! 30a:1. Rav Huna’s statement starts on 29b. The discussion of sounding the shofar on Shabbat distinguishes being in the court’s town from being before the court. This tests the location requirement in the opening interpretation without deciding later objections. -/
namespace Talmud.WithTheCourtMeansInItsPresence
open Catalog

def words : List String := ["ועם", "בית", "דין", "מאי", "ועם", "ב\"ד", "בפני", "בית", "דין", "לאפוקי", "שלא", "בפני", "בית", "דין", "דלא"]

abbrev local803 (courtInTown present : Bool) := courtInTown && present

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["ועם", "בית", "דין"]) else
  false

theorem textualCase (c p : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 9 = ["ועם", "בית", "דין", "מאי", "ועם", "ב\"ד", "בפני", "בית", "דין"]) ∧
    (local803 c p ≠ c ↔ c = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 9).take 6 = ["לאפוקי", "שלא", "בפני", "בית", "דין", "דלא"]) ∧
    (local803 c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WithTheCourtMeansInItsPresence
