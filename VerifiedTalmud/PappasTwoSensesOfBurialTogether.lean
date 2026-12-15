import VerifiedTalmud.Catalog
/-! 45b:6. Record the apparent contradiction before distinguishing proximity from identity of grave. The affirmative statement allows the surrounding area. The negative one excludes the same grave. -/
namespace Talmud.PappasTwoSensesOfBurialTogether
open Catalog

def words : List String := ["נקברין", "עמו", "והתניא", "אין", "נקברין", "עמו", "אמר", "רב", "פפא", "מאי", "עמו", "עמו", "בתפיסתו"]

inductive Place where | sameGrave | surrounding | elsewhere deriving DecidableEq
abbrev near (p : Place) := p ≠ .elsewhere

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 7).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 6 = ["נקברין", "עמו", "והתניא", "אין", "נקברין", "עמו"]) ∧
    (¬ ∃ p : Place, near p ∧ ¬ near p) := by
  refine ⟨by decide, ?_⟩
  exact fun ⟨_, h, k⟩ => k h

theorem consequence (p : Place) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 7 = ["אמר", "רב", "פפא", "מאי", "עמו", "עמו", "בתפיסתו"]) ∧
    ((near p ∧ p ≠ .sameGrave) ↔ p = .surrounding) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PappasTwoSensesOfBurialTogether
