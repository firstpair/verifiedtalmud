import VerifiedTalmud.Catalog
/-! 82b:1. Use formal ranks only to analyze the proposed comparison. Rava questions the premise that one life has greater worth. No rank is assigned to an actual person. A tie provides a counterexample to any assumption of automatic preference. -/
namespace Talmud.TheSymmetryOfRavasQuestion
open Catalog

def words : List String := ["ורוצח", "גופיה", "מנא", "לן", "סברא", "היא", "דההוא", "דאתא", "לקמיה", "(דרבא)", "אמר", "ליה", "אמר", "לי", "מרי", "דוראי", "קטליה", "לפלניא", "ואי", "לא", "קטילנא", "לך", "א\"ל", "נקטלך", "ולא", "תקטול", "מאי", "חזית", "דדמא", "דידך", "סומק", "טפי", "דילמא", "דמא", "דההוא", "גברא", "סומק", "טפי"]

abbrev favors (a b : Nat) : Prop := b < a

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 1 = ["(דרבא)"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 4 = ["דההוא", "דאתא", "לקמיה", "(דרבא)"] ∧
     (words.drop 26).take 12 = ["מאי", "חזית", "דדמא", "דידך", "סומק", "טפי", "דילמא", "דמא", "דההוא", "גברא", "סומק", "טפי"]) ∧
    (favors a b → ¬ favors b a) := by
  refine ⟨by decide, ?_⟩
  unfold favors; omega

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 26).take 6 = ["מאי", "חזית", "דדמא", "דידך", "סומק", "טפי"] ∧
     (words.drop 32).take 6 = ["דילמא", "דמא", "דההוא", "גברא", "סומק", "טפי"]) ∧
    (∀ n : Nat, ¬ favors n n) := by
  refine ⟨by decide, ?_⟩
  intro n; unfold favors; omega

end Talmud.TheSymmetryOfRavasQuestion
