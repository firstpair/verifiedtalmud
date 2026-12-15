import VerifiedTalmud.Catalog
/-! 76b:9. Model the simultaneous activities in the supplied reading as a single time step. Represent Rabba’s sitting and immediate rising as adjacent narrative events without specifying real duration. -/
namespace Talmud.TwoBriefVowExaminations
open Catalog

def words : List String := ["חייא", "בר", "רב", "שדי", "גירא", "ובדיק", "רבה", "ב\"ר", "הונא", "יתיב", "וקאים"]

abbrev concurrent (a b : Nat) := a = b
abbrev consecutive (a b : Nat) := b = a+1

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav» then decide ((words.drop 0).take 3 = ["חייא", "בר", "רב"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 6).take 3 = ["רבה", "ב\"ר", "הונא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 0).take 6 = ["חייא", "בר", "רב", "שדי", "גירא", "ובדיק"]) ∧
    (concurrent a b → ¬ consecutive a b) := by
  refine ⟨by decide, ?_⟩
  unfold concurrent consecutive; omega

theorem consequence (a b : Nat) :
    (inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 6).take 5 = ["רבה", "ב\"ר", "הונא", "יתיב", "וקאים"]) ∧
    (consecutive a b → ¬ ∃ n : Nat, a < n ∧ n < b) := by
  refine ⟨by decide, ?_⟩
  unfold consecutive; omega

end Talmud.TwoBriefVowExaminations
