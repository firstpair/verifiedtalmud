import VerifiedTalmud.Catalog
/-! 90b:13. The alternate account of Rabban Gamliel’s reply finds the present statement obvious. A counterexample separates universal life today from the additional future conclusion. The interpretation adds a comparison across times for each addressee. The implication below is conditional on that interpretive premise. -/
namespace Talmud.AliveTodayAndInTheWorldToCome
open Catalog

def words : List String := ["וי\"א", "מן", "המקרא", "הזה", "אמר", "להם", "(דברים", "ד,", "ד)", "ואתם", "הדבקים", "בה'", "אלהיכם", "חיים", "כלכם", "היום", "(פשיטא", "דחיים", "כולכם", "היום", "אלא", "אפילו", "ביום", "שכל", "העולם", "כולם", "מתים", "אתם", "חיים)", "מה", "היום", "כולכם", "קיימין", "אף", "לעוה\"ב", "כולכם", "קיימין"]

abbrev analogy822 (today future : Nat → Prop) := ∀ i, today i → future i

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 4).take 2 = ["אמר", "להם"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 6 = ["וי\"א", "מן", "המקרא", "הזה", "אמר", "להם"] ∧
     (words.drop 13).take 3 = ["חיים", "כלכם", "היום"]) ∧
    (∃ now later : Nat → Prop, (∀ i, now i) ∧ ¬ (∀ i, later i)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ => True, fun _ => False, fun _ => trivial, fun h => h 0⟩

theorem consequence (now later : Nat → Prop) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 29).take 8 = ["מה", "היום", "כולכם", "קיימין", "אף", "לעוה\"ב", "כולכם", "קיימין"]) ∧
    ((∀ i, now i) → analogy822 now later → ∀ i, later i) := by
  refine ⟨by decide, ?_⟩
  intro h a i
  exact a i (h i)

end Talmud.AliveTodayAndInTheWorldToCome
