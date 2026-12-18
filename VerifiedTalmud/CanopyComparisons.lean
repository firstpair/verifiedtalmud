import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CanopyComparisons
open Catalog

/- SOURCE: Nedarim 50b:10.
MODELING: Join Bar Kappara's two comparisons as an abstract ordered model of reward. Assume the first comparison concerns the same earthly baseline as the second and take both increases strictly. No actual valuation of future reward follows. -/

def chain (p : Person) (present : Nat) (obedient : Nat) (future : Nat) := p=«bar-kappara» ∧ present<obedient ∧ obedient<future

def attribution10 : List String := ["רבי", "עבד", "ליה", "הלולא", "לר\"ש", "ברבי", "כתב", "על", "בית", "גננא", "עשרין", "וארבעה", "אלפין", "ריבואין", "דינרין", "נפקו", "על", "בית", "גננא", "דין", "ולא", "אזמניה", "לבר", "קפרא", "אמר", "ליה", "אם", "לעוברי", "רצונו", "כך", "לעושי", "רצונו", "על", "אחת", "כמה", "וכמה", "אזמניה", "אמר", "לעושי", "רצונו", "בעולם", "הזה", "כך", "לעוה\"ב", "עאכ\"ו:"]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution10.drop 0).take 1 = ["רבי"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((attribution10.drop 4).take 2 = ["לר\"ש", "ברבי"]) else
  false

theorem roomForIntermediateReward (present : Nat) (obedient : Nat) (future : Nat) : (participant «rabi» = true ∧
     participant «rabbi-shimon-b-rabbi» = true) ∧
    (chain «bar-kappara» present obedient future → present+2≤future) := by
  refine ⟨by decide, ?_⟩
  unfold chain at *
  grind

theorem minimumSpread (present : Nat) (obedient : Nat) (future : Nat) : (participant «rabi» = true ∧
     participant «rabbi-shimon-b-rabbi» = true) ∧
    (chain «bar-kappara» present obedient future → future=present+2 → obedient=present+1) := by
  refine ⟨by decide, ?_⟩
  unfold chain at *
  grind

end Talmud.CanopyComparisons
