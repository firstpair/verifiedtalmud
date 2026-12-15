import VerifiedTalmud.Catalog
/-! 69b:8. Use the indexed alias Rav Hanina. The two words after his name distinguish the inference from the preceding narrative. Read the final word as truth and locate it after the possessive expression for the seal. -/
namespace Talmud.HaninasInferenceAboutTheSeal
open Catalog

def words : List String := ["אמר", "רב", "חנינא", "שמע", "מינה", "חותמו", "של", "הקב\"ה", "אמת"]

abbrev expositor := «rabbi-chanina-b-chama»
abbrev formula := (words.drop 3).take 2
abbrev conclusion := words.drop 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 1).take 2 = ["רב", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "חנינא", "שמע", "מינה"]) ∧
    (expositor = «rabbi-chanina-b-chama» ∧ formula = ["שמע","מינה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 5).take 4 = ["חותמו", "של", "הקב\"ה", "אמת"]) ∧
    (conclusion.head? = some "חותמו" ∧ conclusion.drop 3 = ["אמת"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaninasInferenceAboutTheSeal
