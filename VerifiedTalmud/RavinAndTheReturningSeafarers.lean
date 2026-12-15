import VerifiedTalmud.Catalog
/-! 10b:4. Count Ravin separately and leave the size of the accompanying group unspecified. The text reports a collective statement. Expand the abbreviation according to the aligned edition. The model counts repetitions of the attribution, without assuming independent votes. -/
namespace Talmud.RavinAndTheReturningSeafarers
open Catalog

def words : List String := ["כי", "אתא", "רבין", "וכל", "נחותי", "ימא", "אמרוה", "כר\"ש", "בן", "יהוצדק"]

abbrev reporters (others : Nat) := others + 1
abbrev attributedTo (others : Nat) := List.replicate (reporters others) «rabbi-shimon-b-yehotsadak»

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 1 = ["רבין"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 7).take 3 = ["כר\"ש", "בן", "יהוצדק"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 0).take 6 = ["כי", "אתא", "רבין", "וכל", "נחותי", "ימא"]) ∧
    ((attributedTo n).length = n + 1) := by
  refine ⟨by decide, ?_⟩
  simp [attributedTo, reporters]

theorem consequence (n : Nat) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 6).take 4 = ["אמרוה", "כר\"ש", "בן", "יהוצדק"]) ∧
    («rabbi-shimon-b-yehotsadak» ∈ attributedTo n ∧ «ravin» ∉ attributedTo n) := by
  refine ⟨by decide, ?_⟩
  simp [attributedTo, reporters]; decide

end Talmud.RavinAndTheReturningSeafarers
