import VerifiedTalmud.Catalog
import VerifiedTalmud.FirstFruitsBroughtInDoubt
/-! 81a:10. The question continues at 81b. Import Rabba’s explanation from paragraphs 2–5. Use one tree for Rabbi Meir and two for the Rabbis represented by the other branch. Under the imported proposed explanation, compare doubt with established ownership in the obligation cases. The reply is distinct from the introductory attribution. -/
namespace Talmud.EliyakimsQuestionAboutTreeCounts
open Catalog

def words : List String := ["א\"ל", "ר\"ש", "בן", "אליקים", "לר'", "אלעזר"]

abbrev doubt := Talmud.FirstFruitsBroughtInDoubt.doubtful
abbrev action := Talmud.FirstFruitsBroughtInDoubt.bringRecite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-eliyakim» then decide ((words.drop 1).take 3 = ["ר\"ש", "בן", "אליקים"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 2 = ["לר'", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-eliyakim» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 6 = ["א\"ל", "ר\"ש", "בן", "אליקים", "לר'", "אלעזר"]) ∧
    (∃ one : Person, doubt one 1 = true ∧ doubt one 2 = false ∧ (∀ p : Person, p ≠ one → doubt p 2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨«rabbi-meir», by decide, by decide, ?_⟩
  intro p hp
  simp [doubt,Talmud.FirstFruitsBroughtInDoubt.doubtful,hp]

theorem consequence (d : Bool) :
    (inPassage «rabbi-shimon-b-eliyakim» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 1).take 3 = ["ר\"ש", "בן", "אליקים"] ∧
     (words.drop 4).take 2 = ["לר'", "אלעזר"]) ∧
    ((action d).1 = true ∧ ((action d).2 = false ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.EliyakimsQuestionAboutTreeCounts
