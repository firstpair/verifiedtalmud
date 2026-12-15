import VerifiedTalmud.Catalog
/-! 58a:2. Limit the comparison to the two crowds described by Rav Hamnuna. The catalog reference identifies the book of Jeremiah. Model the recorded contrast only. The passage does not distinguish numbered sages named Hamnuna. -/
namespace Talmud.TwoCrowdsAndTheCitationOfJeremiah
open Catalog

def words : List String := ["ואמר", "רב", "המנונא", "הרואה", "אוכלוסי", "ישראל", "אומר", "ברוך", "חכם", "הרזים", "אוכלוסי", "עובדי", "כוכבים", "אומר", "(ירמיהו", "נ,", "יב)", "בושה", "אמכם", "וגו'"]

abbrev sourceBook := «jeremiah»
inductive Response where | secrets | citation deriving DecidableEq
abbrev response (israel : Bool) := if israel then Response.secrets else .citation

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 14).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «jeremiah» = true ∧
     (words.drop 3).take 7 = ["הרואה", "אוכלוסי", "ישראל", "אומר", "ברוך", "חכם", "הרזים"] ∧
     (words.drop 10).take 7 = ["אוכלוסי", "עובדי", "כוכבים", "אומר", "(ירמיהו", "נ,", "יב)"]) ∧
    (sourceBook = «jeremiah» ∧ (response i = .citation ↔ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Bool) :
    (inPassage «jeremiah» = true ∧
     (words.drop 7).take 3 = ["ברוך", "חכם", "הרזים"] ∧
     (words.drop 17).take 3 = ["בושה", "אמכם", "וגו'"]) ∧
    (response a = response b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoCrowdsAndTheCitationOfJeremiah
