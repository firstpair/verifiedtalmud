import VerifiedTalmud.Catalog
/-! 88b:1. Rava begins his reply on 88a. His first-person plural continues here. In his reading of Proverbs 11:3, wholehearted acceptance belongs with integrity and guidance. Rava assigns the second half of the verse to deceit. Within this contrast equal outcomes force the same path. This states his reading of the verse. -/
namespace Talmud.RavasTwoReadingsOfTheSameVerse
open Catalog

def words : List String := ["דסגינן", "בשלימותא", "כתיב", "בן", "(משלי", "יא,", "ג)", "תומת", "ישרים", "תנחם", "הנך", "אינשי", "דסגן", "בעלילותא", "כתיב", "בהו", "(משלי", "יא,", "ג)", "וסלף", "בוגדים", "ישדם:"]

inductive Path862 where | integrity | deceit deriving DecidableEq
inductive End862 where | guidance | ruin deriving DecidableEq
abbrev reading862 : Path862 → End862 | .integrity => .guidance | .deceit => .ruin

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["דסגינן", "בשלימותא"]) else
  false

theorem textualCase (p : Path862) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["דסגינן", "בשלימותא", "כתיב", "בן"] ∧
     (words.drop 7).take 3 = ["תומת", "ישרים", "תנחם"]) ∧
    (reading862 p = .guidance ↔ p = .integrity) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p q : Path862) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 4 = ["הנך", "אינשי", "דסגן", "בעלילותא"] ∧
     (words.drop 19).take 3 = ["וסלף", "בוגדים", "ישדם:"]) ∧
    (reading862 p = reading862 q ↔ p = q) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

end Talmud.RavasTwoReadingsOfTheSameVerse
