import VerifiedTalmud.Catalog
/-! 16b:7. Mar Shmuel is taken as the amora Shmuel. The count of years is the model’s reading of the two episodes. Shmuel calls him negligent: for everyone else it is permitted, for him it is forbidden. -/
namespace Talmud.RelyingOnShmuelsEruv
open Catalog

def words : List String := ["ההוא", "סמיא", "דהוה", "מסדר", "מתניתא", "קמיה", "דמר", "שמואל", "חזייה", "דהוה", "עציב", "אמר", "ליה", "אמאי", "עציבת", "אמר", "ליה", "דלא", "אותיבי", "ערובי", "תבשילין", "אמר", "ליה", "סמוך", "אדידי", "לשנה", "חזייה", "דהוה", "עציב", "אמר", "ליה", "אמאי", "עציבת", "אמר", "ליה", "דלא", "אותיבי", "ערובי", "תבשילין", "אמר", "ליה", "פושע", "את", "לכולי", "עלמא", "שרי", "לדידך", "אסור"]

abbrev mayRely (yearsForgotten : Nat) := decide (yearsForgotten ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 2 = ["דמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 2 = ["סמוך", "אדידי"]) ∧
    (mayRely 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 41).take 7 = ["פושע", "את", "לכולי", "עלמא", "שרי", "לדידך", "אסור"]) ∧
    (mayRely 2 = false ∧ mayRely 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RelyingOnShmuelsEruv
