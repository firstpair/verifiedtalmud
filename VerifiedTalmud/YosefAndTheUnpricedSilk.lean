import VerifiedTalmud.Catalog
/-! 7b:12. Model the possible valuations by an interval. Rav Yosef’s comparison to money concerns a known amount, independently of whether a named price was promised. Assume an ordered interval. This is the premise at the page boundary, leaving the further legal argument to the continuation. -/
namespace Talmud.YosefAndTheUnpricedSilk
open Catalog

def words : List String := ["איכא", "דאמרי", "בכל", "דהו", "נמי", "פליגי", "רב", "יוסף", "אמר", "שוה", "כסף", "הרי", "הוא", "ככסף", "מה", "כסף", "דקיץ"]

abbrev determined (low high : Nat) := low = high
abbrev sufficient (low minimum : Nat) := minimum ≤ low

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 2).take 4 = ["בכל", "דהו", "נמי", "פליגי"] ∧
     (words.drop 6).take 11 = ["רב", "יוסף", "אמר", "שוה", "כסף", "הרי", "הוא", "ככסף", "מה", "כסף", "דקיץ"]) ∧
    (sufficient m m ∧ ¬ determined m (m+1)) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient determined
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 5 = ["שוה", "כסף", "הרי", "הוא", "ככסף"] ∧
     (words.drop 14).take 3 = ["מה", "כסף", "דקיץ"]) ∧
    (a ≤ b → (determined a b ↔ b-a = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold determined
  omega

end Talmud.YosefAndTheUnpricedSilk
