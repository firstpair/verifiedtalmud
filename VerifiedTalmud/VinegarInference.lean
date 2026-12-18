import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.VinegarInference
open Catalog

/- SOURCE: Pesachim 41a:4–5.
MODELING: Read Ashi's proposed inference from Shmuel as a dichotomy. The response allows the two proposed effects to be absent together. No empirical assertion is implied. -/

def premise (p : Person) (shrinks : Prop) := p=«shmuel-(amora)» ∧ ¬shrinks

def exhaustive (shrinks : Prop) (leavens : Prop) := shrinks ∨ leavens

def candidate (p : Person) (shrinks : Prop) (leavens : Prop) := p=«rav-ashi» ∧ (¬shrinks → leavens)

def attribution4 : List String := ["א\"ר", "אשי", "כוותיה", "דרב", "כהנא", "מסתברא", "מדאמר", "שמואל", "אין", "הלכה", "כרבי", "יוסי", "מאי", "לאו", "צמותי", "הוא", "דלא", "צמית", "הא", "חמועי", "מחמעא"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution4.drop 2).take 3 = ["כוותיה", "דרב", "כהנא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution4.drop 10).take 2 = ["כרבי", "יוסי"]) else
  false

theorem missingPremise (shrinks : Prop) (leavens : Prop) : (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (premise «shmuel-(amora)» shrinks → (candidate «rav-ashi» shrinks leavens ↔ exhaustive shrinks leavens)) := by
  refine ⟨by decide, ?_⟩
  unfold premise exhaustive candidate at *
  grind

theorem counterexampleClass (shrinks : Prop) (leavens : Prop) : (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (¬candidate «rav-ashi» shrinks leavens ∧ ¬exhaustive shrinks leavens ↔ ¬shrinks ∧ ¬leavens) := by
  refine ⟨by decide, ?_⟩
  unfold exhaustive candidate at *
  grind

end Talmud.VinegarInference
