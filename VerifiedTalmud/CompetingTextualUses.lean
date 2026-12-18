import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CompetingTextualUses
open Catalog

/- SOURCE: Ketubot 29b:2–5.
MODELING: Compare the three uses in Pappa's derivation with the challenge from additional textual demands. Assume each independent reading consumes one occurrence. Do not decide whether reuse is possible. -/

def allocation (p : Person) (available : Nat) (reserved : Nat) (extra : Nat) := p=«rav-pappa» ∧ available=3 ∧ reserved+extra≤available ∧ 1≤reserved

def attribution2 : List String := ["והני", "בני", "קנסא", "נינהו", "ואמאי", "איקרי", "כאן", "(דברים", "כב,", "יט)", "ולו", "תהיה", "לאשה", "אשה", "הראויה", "לו", "אמר", "ריש", "לקיש", "(דברים", "כב,", "טו)", "נערה", "נערה", "הנערה", "חד", "לגופיה", "וחד", "לאתויי", "חייבי", "לאוין", "וחד", "לאתויי", "חייבי", "כריתות"]
def attribution4 : List String := ["ורב", "פפא", "מ\"ט", "לא", "אמר", "כר\"ל", "ההוא", "מיבעי", "ליה", "לכדאביי", "דאמר", "אביי", "בא", "עליה", "ומתה", "פטור", "שנאמר", "(דברים", "כב,", "יט)", "ונתן", "לאבי", "הנערה", "לאבי", "נערה", "ולא", "לאבי", "מתה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution2.drop 17).take 2 = ["ריש", "לקיש"]) else
  if p = «abaye» then decide ((attribution4.drop 10).take 2 = ["דאמר", "אביי"]) else
  false

theorem expansionCapacity (available : Nat) (reserved : Nat) (extra : Nat) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «abaye» = true) ∧
    (allocation «rav-pappa» available reserved extra → extra≤2) := by
  refine ⟨by decide, ?_⟩
  unfold allocation at *
  grind

theorem costOfAnotherReading (available : Nat) (reserved : Nat) (extra : Nat) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «abaye» = true) ∧
    (allocation «rav-pappa» available reserved extra → extra=2 → reserved=1) := by
  refine ⟨by decide, ?_⟩
  unfold allocation at *
  grind

end Talmud.CompetingTextualUses
