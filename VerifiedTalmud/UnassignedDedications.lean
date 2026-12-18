import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.UnassignedDedications
open Catalog

/- SOURCE: Arakhin 29a:2.
MODELING: Compare the two default destinations in the quoted dispute. Hold specified amounts fixed. The generation of Judah ben Beteira remains unresolved. -/

def account (unspecified : Nat) (maintenance : Nat) (priests : Nat) (total : Nat) := total=maintenance+priests+unspecified

def upkeep (unspecified : Nat) (maintenance : Nat) (temple : Nat) := temple=maintenance+unspecified

def priestly (maintenance : Nat) (temple : Nat) := temple=maintenance

def attribution2 : List String := ["ר'", "יהודה", "בן", "בתירא", "אומר", "סתם", "חרמים", "לבדק", "הבית", "כו':", "בשלמא", "רבנן", "כדקא", "מפרשי", "טעמייהו", "וטעמא", "דרבי", "יהודה", "בן", "בתירא", "אלא", "רבי", "יהודה", "בן", "בתירא", "האי", "כשדה", "החרם", "מאי", "עביד", "ליה"]

def participant (p : Person) : Bool :=
  if p = «yehuda-ben-beteira-unspecified» then decide ((attribution2.drop 0).take 4 = ["ר'", "יהודה", "בן", "בתירא"]) else
  false

theorem coincidence (unspecified : Nat) (maintenance : Nat) (priests : Nat) (total : Nat) (temple : Nat) : (participant «yehuda-ben-beteira-unspecified» = true) ∧
    (account unspecified maintenance priests total → (upkeep unspecified maintenance temple ∧ priestly maintenance temple ↔ total=maintenance+priests ∧ temple=maintenance)) := by
  refine ⟨by decide, ?_⟩
  unfold account upkeep priestly at *
  grind

theorem residualTransfer (unspecified : Nat) (maintenance : Nat) (priests : Nat) (total : Nat) (temple : Nat) : (participant «yehuda-ben-beteira-unspecified» = true) ∧
    (account unspecified maintenance priests total → priestly maintenance temple → total-temple=priests+unspecified) := by
  refine ⟨by decide, ?_⟩
  unfold account priestly at *
  grind

end Talmud.UnassignedDedications
