import VerifiedTalmud.Catalog
/-! 19a:12–13. The alternative explanations consider doing both acts together or making do with one. Count acts only. A true flag means the priests act as agents of Heaven. The model treats the two kinds of agency as exclusive, as the challenge in this paragraph does. -/
namespace Talmud.PriestsAsHeavenlyAgents
open Catalog

def paragraph12 : List String := ["אי", "נמי", "שלא", "תזוח", "דעתו", "עליו", "דאי", "לא", "תימא", "הכי", "נעבדינהו", "לתרוייהו", "בהדי", "הדדי", "אי", "נמי", "תסגי", "ליה", "בחדא"]
def paragraph13 : List String := ["ואמרו", "לו", "אישי", "כהן", "גדול", "וכו'", "לימא", "תהוי", "תיובתא", "דרב", "הונא", "בריה", "דרב", "יהושע", "דאמר", "רב", "הונא", "בריה", "דרב", "יהושע", "הני", "כהני", "שלוחי", "דרחמנא", "נינהו", "דאי", "אמרת", "שלוחי", "דידן", "נינהו"]

def words : List String := paragraph12 ++ paragraph13
abbrev ourAgents (ofHeaven : Bool) := !ofHeaven

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 28).take 5 = ["דרב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 10).take 4 = ["נעבדינהו", "לתרוייהו", "בהדי", "הדדי"] ∧
     (words.drop 16).take 3 = ["תסגי", "ליה", "בחדא"]) ∧
    (n = 2 → n - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 39).take 5 = ["הני", "כהני", "שלוחי", "דרחמנא", "נינהו"]) ∧
    (ourAgents h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PriestsAsHeavenlyAgents
