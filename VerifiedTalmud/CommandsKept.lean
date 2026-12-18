import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CommandsKept
open Catalog

/- SOURCE: Chullin 92a:21.
MODELING: Use Ulla's commandments, not Yehuda's count of people, and partition by observance. -/

def account (p : Person) (accepted : Nat) (kept : Nat) (missed : Nat) := p=«ulla» ∧ accepted=30 ∧ kept=3 ∧ accepted=kept+missed

def attribution21 : List String := ["רבי", "יהודה", "אומר", "אלו", "שלשים", "צדיקי", "אומות", "העולם", "שאומות", "העולם", "מתקיימים", "עליהם", "עולא", "אמר", "אלו", "שלשים", "מצות", "שקבלו", "עליהם", "בני", "נח", "ואין", "מקיימין", "אלא", "שלשה", "אחת"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution21.drop 0).take 2 = ["רבי", "יהודה"]) else
  false

theorem proportion (accepted : Nat) (kept : Nat) (missed : Nat) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    (account «ulla» accepted kept missed → missed=9*kept) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

theorem reachingParity (accepted : Nat) (kept : Nat) (missed : Nat) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    (account «ulla» accepted kept missed → ∀ n : Nat, (missed≤kept+2*n ↔ 12≤n)) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

end Talmud.CommandsKept
