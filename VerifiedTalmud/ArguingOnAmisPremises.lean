import VerifiedTalmud.Catalog
/-! 63a:4. The question two paragraphs earlier names Abaye. The aligned translation identifies him as explaining Ami’s view on its own terms. Use this report as a counterexample to the implication. -/
namespace Talmud.ArguingOnAmisPremises
open Catalog

def words : List String := ["לדבריו", "דרבי", "אמי", "קאמר", "וליה", "לא", "סבירא", "ליה"]

abbrev position1261 (adopts explains : Bool) := (adopts,explains)
abbrev report1261 := («abaye»,«rabbi-ammi»,position1261 false true)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 3).take 1 = ["קאמר"]) else
  if p = «rabbi-ammi» then decide ((words.drop 1).take 2 = ["דרבי", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 0).take 8 = ["לדבריו", "דרבי", "אמי", "קאמר", "וליה", "לא", "סבירא", "ליה"]) ∧
    (report1261.1 = «abaye» ∧ report1261.2.1 = «rabbi-ammi» ∧ report1261.2.2 = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 3).take 5 = ["קאמר", "וליה", "לא", "סבירא", "ליה"]) ∧
    (¬ (∀ p : Bool × Bool, p.2 = true → p.1 = true)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact (by decide : false ≠ true) (h report1261.2.2 rfl)

end Talmud.ArguingOnAmisPremises
