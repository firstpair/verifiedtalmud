import VerifiedTalmud.Catalog
/-! 69a:13–14. Compare a witnessed count with the proposed sufficiency of a final examination. Hold the other assumptions of the objection fixed. Apply the reply’s attribution to Akiva without imposing his premise on the contrasting view. -/
namespace Talmud.AkivasCountingRequirementAndTheDaytimeObjection
open Catalog

def paragraph13 : List String := ["ואי", "ס\"ד", "לא", "בעינן", "ספורין", "לפנינו", "ביממא", "נמי", "נטבלינה", "דילמא", "יולדת", "זכר", "בזוב", "היא", "ועבדה", "לה", "ספורין", "אלא", "לאו", "שמע", "מינה", "בעינן", "ספורין", "בפנינו"]
def paragraph14 : List String := ["ולאו", "מי", "אוקימנא", "כר\"ע", "דאמר", "בעינן", "ספורין", "לפנינו"]

def words : List String := paragraph13 ++ paragraph14
abbrev authority := «rabbi-akiva»
abbrev sufficient (strict witnessed lastDay : Bool) := witnessed || (!strict && lastDay)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 27).take 1 = ["כר\"ע"]) else
  false

theorem textualCase (w d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 7 = ["לא", "בעינן", "ספורין", "לפנינו", "ביממא", "נמי", "נטבלינה"] ∧
     (words.drop 14).take 3 = ["ועבדה", "לה", "ספורין"]) ∧
    (sufficient false w d ≠ sufficient true w d ↔ w = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 24).take 8 = ["ולאו", "מי", "אוקימנא", "כר\"ע", "דאמר", "בעינן", "ספורין", "לפנינו"]) ∧
    (authority = «rabbi-akiva» ∧ sufficient true false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AkivasCountingRequirementAndTheDaytimeObjection
