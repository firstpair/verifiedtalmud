import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LimitedBurden
open Catalog

/- SOURCE: Menachot 109a:8–10.
MODELING: Rava reads both the gift and ascetic undertaking as bounded by effort to reach the house of Onias. Use hypothetical ordered travel costs, without conferring sanctuary status. -/

def limitedBurden (p : Person) (near : Nat) (temple : Nat) (budget : Nat) := p=rava ∧ (near≤budget ∧ ¬temple≤budget)

def attribution9 : List String := ["אלא", "אמר", "רבא", "אדם", "זה", "לדורון", "נתכוין", "אמר", "אי", "סגיא", "בבית", "חוניו", "טרחנא", "טפי", "לא", "מצינא", "לאיצטעורי"]

def participant (p : Person) : Bool :=
  if p = «חוניו» then decide ((attribution9.drop 11).take 1 = ["חוניו"]) else
  false

theorem criterion (near : Nat) (temple : Nat) (budget : Nat) (h : limitedBurden rava near temple budget) : (participant «חוניו» = true) ∧
    (near<temple) := by
  refine ⟨by decide, ?_⟩
  unfold limitedBurden at *
  grind

theorem consequence (near : Nat) (temple : Nat) : (participant «חוניו» = true) ∧
    (limitedBurden rava near temple near ↔ near<temple) := by
  refine ⟨by decide, ?_⟩
  unfold limitedBurden at *
  grind

end Talmud.LimitedBurden
