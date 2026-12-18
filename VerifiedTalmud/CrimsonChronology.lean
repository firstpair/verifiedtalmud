import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CrimsonChronology
open Catalog

/- SOURCE: Rosh Hashanah 31b:16–17.
MODELING: Index years from zero with forty-year stages of business, learning and teaching. Assume destruction occurred during teaching or at its start, and test proposals predating the forty years of non-whitening. No absolute dates. -/

def life (p : Person) (destruction : Nat) := p=«rabban-yochanan-b-zakkai» ∧ 80≤destruction ∧ destruction<120

def priorProposal (p : Person) (age : Nat) (destruction : Nat) := p=«rav-pappa» ∧ age+40<destruction

def attribution16 : List String := ["ורב", "פפא", "מאי", "טעמא", "לא", "אמר", "כרב", "נחמן", "בר", "יצחק", "אמר", "לך", "אי", "ס\"ד", "רבן", "יוחנן", "בן", "זכאי", "בימי", "רבן", "יוחנן", "בן", "זכאי", "מי", "הוה", "לשון", "של", "זהורית", "והתניא", "כל", "שנותיו", "של", "רבן", "יוחנן", "בן", "זכאי", "מאה", "ועשרים", "שנה", "מ'", "שנה", "עסק", "בפרקמטיא", "מ'", "שנה", "למד", "מ'", "שנה", "לימד"]

def participant (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((attribution16.drop 6).take 4 = ["כרב", "נחמן", "בר", "יצחק"]) else
  false

theorem teachingExcluded (age : Nat) (destruction : Nat) : (participant «rav-nahman-b-yitzhak» = true) ∧
    (life «rabban-yochanan-b-zakkai» destruction → priorProposal «rav-pappa» age destruction → age<80) := by
  refine ⟨by decide, ?_⟩
  unfold life priorProposal at *
  grind

theorem studentWindow (destruction : Nat) : (participant «rav-nahman-b-yitzhak» = true) ∧
    (life «rabban-yochanan-b-zakkai» destruction → ((∃ year : Nat, 40≤year ∧ year<80 ∧ priorProposal «rav-pappa» year destruction) ↔ 80<destruction)) := by
  refine ⟨by decide, ?_⟩
  unfold life priorProposal
  intro h
  constructor
  · rintro ⟨y,h₁,h₂,h₃⟩
    grind
  · intro h₁
    exact ⟨40,by decide,by decide,rfl,by omega⟩

end Talmud.CrimsonChronology
