import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SesameIntent
open Catalog

/- SOURCE: Menachot 16b:23–25.
MODELING: The objection to invoking Meir separates a full measure in one intention from a cumulative amount. Use equal positive units, with no attribution of the anonymous outcomes. -/

def sesameIntent (p : Person) (part : Nat) (other : Nat) (threshold : Nat) := p=«rabbi-meir» ∧ (part<threshold ∧ other<threshold ∧ threshold≤part+other)

def attribution23 : List String := ["הקטיר", "שומשום", "לאכול", "שומשום", "עד", "שכלה", "קומץ", "כולו", "רב", "חסדא", "ורב", "המנונא", "ורב", "ששת", "חד", "אמר", "פיגול", "וחד", "אמר", "פסול", "וחד", "אמר", "כשר"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution23.drop 8).take 3 = ["רב", "חסדא", "ורב"]) else
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution23.drop 10).take 2 = ["ורב", "המנונא"]) else
  if p = «rav-sheshet» then decide ((attribution23.drop 12).take 2 = ["ורב", "ששת"]) else
  false

theorem criterion (part : Nat) (other : Nat) (threshold : Nat) (h : part<threshold ∧ other<threshold) : (participant «rav-chisda» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «rav-sheshet» = true) ∧
    (sesameIntent «rabbi-meir» part other threshold ↔ threshold-part≤other) := by
  refine ⟨by decide, ?_⟩
  unfold sesameIntent at *
  grind

theorem consequence (part : Nat) (other : Nat) (threshold : Nat) : (participant «rav-chisda» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «rav-sheshet» = true) ∧
    (sesameIntent «rabbi-meir» part other threshold ↔ sesameIntent «rabbi-meir» other part threshold) := by
  refine ⟨by decide, ?_⟩
  unfold sesameIntent at *
  grind

end Talmud.SesameIntent
