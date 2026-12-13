import VerifiedTalmud.Catalog

namespace Talmud.DistinctSabbathClothing
open Catalog

/- SOURCE: Jerusalem Talmud Peah 8:7:8.
MODELING: Formalize Hanina's two garments as distinct valid inventory positions. Do not infer that Simlai's later instruction to make a change necessitates owning another garment. -/

def distinctPair (garments : Nat) (weekday : Nat) (sabbath : Nat) := weekday<garments ∧ sabbath<garments ∧ weekday≠sabbath

theorem minimumProvision (garments : Nat) (weekday : Nat) (sabbath : Nat) : distinctPair garments weekday sabbath → 2≤garments := by
  unfold distinctPair at *
  grind

theorem choiceAtMinimum (garments : Nat) (weekday : Nat) (sabbath : Nat) : garments=2 → (distinctPair garments weekday sabbath ↔ weekday+sabbath=1) := by
  unfold distinctPair at *
  grind

end Talmud.DistinctSabbathClothing
