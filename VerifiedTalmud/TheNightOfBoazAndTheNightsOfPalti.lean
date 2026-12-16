import VerifiedTalmud.Catalog
/-! 20a:1. The explanation compares Boaz’s single night with Palti’s repeated restraint. Many is represented by an unspecified number above one. The inequality quantifies only the duration in the gloss, without assigning numerical merit to either person. -/
namespace Talmud.TheNightOfBoazAndTheNightsOfPalti
open Catalog

def words : List String := ["תוקפו", "של", "בועז", "ענוותנותו", "של", "פלטי", "בן", "ליש", "כדאמרן"]

abbrev nights808 (p : Person) (many : Nat) := if p = «boaz» then 1 else if p = «palti-the-son-of-laish» then many else 0

def inPassage (p : Person) : Bool :=
  if p = «boaz» then decide ((words.drop 2).take 1 = ["בועז"]) else
  if p = «palti-the-son-of-laish» then decide ((words.drop 5).take 3 = ["פלטי", "בן", "ליש"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «boaz» = true ∧
     inPassage «palti-the-son-of-laish» = true ∧
     (words.drop 0).take 8 = ["תוקפו", "של", "בועז", "ענוותנותו", "של", "פלטי", "בן", "ליש"]) ∧
    (1 < n → nights808 «boaz» n < nights808 «palti-the-son-of-laish» n) := by
  refine ⟨by decide, ?_⟩
  have h : «palti-the-son-of-laish» ≠ «boaz» := by decide
  simp [nights808, h]

theorem consequence (n : Nat) :
    (inPassage «boaz» = true ∧
     inPassage «palti-the-son-of-laish» = true ∧
     (words.drop 3).take 6 = ["ענוותנותו", "של", "פלטי", "בן", "ליש", "כדאמרן"]) ∧
    (1 < n → 0 < nights808 «palti-the-son-of-laish» n - nights808 «boaz» n) := by
  refine ⟨by decide, ?_⟩
  have h : «palti-the-son-of-laish» ≠ «boaz» := by decide
  simp [nights808, h] <;> omega

end Talmud.TheNightOfBoazAndTheNightsOfPalti
