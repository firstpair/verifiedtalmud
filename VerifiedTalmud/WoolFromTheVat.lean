import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15b:15. The flag marks wool that was clean when shorn from its mother. The respondent is written with an abbreviation and is not modeled. The question supposes that all wool put into the vat takes the dye. -/
namespace Talmud.WoolFromTheVat
open Catalog

def words : List String := ["שאל", "נימוס", "הגרדי", "את", "ר\"מ", "כל", "עמר", "דנחית", "ליורה", "סליק", "א\"ל", "כל", "מאן", "דהוה", "נקי", "אגב", "אימיה", "סליק", "כל", "דלא", "הוה", "נקי", "אגב", "אימיה", "לא", "סליק"]

abbrev assumed (_clean : Bool) := true
abbrev emerges (clean : Bool) := clean

def inPassage (p : Person) : Bool :=
  if p = «nimos-hagardi» then decide ((words.drop 1).take 2 = ["נימוס", "הגרדי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «nimos-hagardi» = true ∧
     (words.drop 11).take 7 = ["כל", "מאן", "דהוה", "נקי", "אגב", "אימיה", "סליק"]) ∧
    (emerges c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «nimos-hagardi» = true ∧
     (words.drop 5).take 5 = ["כל", "עמר", "דנחית", "ליורה", "סליק"] ∧
     (words.drop 18).take 8 = ["כל", "דלא", "הוה", "נקי", "אגב", "אימיה", "לא", "סליק"]) ∧
    (assumed c ≠ emerges c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WoolFromTheVat
