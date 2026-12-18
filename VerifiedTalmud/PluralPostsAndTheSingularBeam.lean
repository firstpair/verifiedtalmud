import VerifiedTalmud.Catalog
import VerifiedTalmud.SidePostDimensions
/-! 14b:12. The prior question invokes Rabbi Eliezer. Count one post for each of several alleys to test the proposed generic plural. With two alleys, one of each already yields both plurals. The next paragraph explains the plural by referring to the dispute over posts. -/
namespace Talmud.PluralPostsAndTheSingularBeam
open Catalog

def words : List String := ["לא", "מאי", "לחיין", "לחיין", "דעלמא", "אי", "הכי", "קורה", "נמי", "ניתני", "קורות", "ומאי", "קורות", "קורות", "דעלמא"]

abbrev plural1642 (alleys perAlley : Nat) := 1 < alleys * perAlley
abbrev following1642 := Talmud.SidePostDimensions.words
def inPassage (p : Person) : Bool := [«rabbi-eliezer-b-hyrcanus»].contains p

theorem textualCase (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 5 = ["לא", "מאי", "לחיין", "לחיין", "דעלמא"]) ∧
    (1 < n → plural1642 n 1) := by
  refine ⟨by decide, ?_⟩
  simp [plural1642]

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 10 = ["אי", "הכי", "קורה", "נמי", "ניתני", "קורות", "ומאי", "קורות", "קורות", "דעלמא"]) ∧
    (plural1642 2 1 ∧ (following1642.drop 3).take 6 = ["לחיין","שנחלקו","בהן","ר'","אליעזר","וחכמים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PluralPostsAndTheSingularBeam
