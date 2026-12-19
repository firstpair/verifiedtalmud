import VerifiedTalmud.Catalog
/-! 118a:16. Rava explains Rav Ḥisda’s reasoning about a lamb that has learned to wander. The model isolates the need for an alert caused by that new risk. The owner must be unaware of the theft and the lamb must have learned to leave. Other grounds for liability are outside the model. The continuation is 118b:1. -/
namespace Talmud.RavaOnTheWanderingLamb
open Catalog

def words : List String := ["אמר", "רבא"]

def context118bp1 : List String := ["מ\"ט", "דרב", "חסדא", "הואיל", "ואנקטה", "נגרי", "ברייתא"]
def alertNeeded (unaware learnedToStray : Bool) : Bool := unaware && learnedToStray

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    ((context118bp1.drop 0).take 7 = ["מ\"ט", "דרב", "חסדא", "הואיל", "ואנקטה", "נגרי", "ברייתא"] ∧ (alertNeeded true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (unaware learnedToStray : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    ((context118bp1.drop 0).take 7 = ["מ\"ט", "דרב", "חסדא", "הואיל", "ואנקטה", "נגרי", "ברייתא"] ∧ (alertNeeded unaware learnedToStray = true ↔ unaware = true ∧ learnedToStray = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases unaware <;> cases learnedToStray <;> decide

end Talmud.RavaOnTheWanderingLamb
