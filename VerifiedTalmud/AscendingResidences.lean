import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AscendingResidences
open Catalog

/- SOURCE: Ketubot 110b:7–12.
MODELING: For moves among abroad, elsewhere in the Land and Jerusalem use respective ranks zero, one and two. Model only the upward claim, regardless of the stated difference in amenities. -/

def land (current : Nat) (destination : Nat) := current=0 ∧ 1≤destination ∧ destination≤2

def city (current : Nat) (destination : Nat) := current=1 ∧ destination=2

def attribution8 : List String := ["נשא", "אשה", "בא\"י", "וגרשה", "בארץ", "ישראל", "נותן", "לה", "ממעות", "ארץ", "ישראל", "נשא", "אשה", "בא\"י", "וגרשה", "בקפוטקיא", "נותן", "לה", "ממעות", "ארץ", "ישראל", "נשא", "אשה", "בקפוטקיא", "וגרשה", "בארץ", "ישראל", "נותן", "לה", "ממעות", "ארץ", "ישראל", "רבן", "שמעון", "בן", "גמליאל", "אומר", "נותן", "לה", "ממעות", "קפוטקיא", "נשא", "אשה", "בקפוטקיא", "וגרשה", "בקפוטקיא", "נותן", "לה", "ממעות", "קפוטקיא:"]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution8.drop 32).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem allAscents (current : Nat) (destination : Nat) : (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (destination≤2 → (land current destination ∨ city current destination ↔ current<destination)) := by
  refine ⟨by decide, ?_⟩
  unfold land city at *
  grind

theorem twostepRoute (current : Nat) (destination : Nat) : (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (∀ middle, (land current middle ∨ city current middle) → (land middle destination ∨ city middle destination) → middle=1 ∧ land current destination) := by
  refine ⟨by decide, ?_⟩
  unfold land city at *
  grind

end Talmud.AscendingResidences
