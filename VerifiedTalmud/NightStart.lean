import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NightStart
open Catalog

/- SOURCE: Megillah 19a:11–12.
MODELING: Shimon’s reading begins at On that night. Compare suffix coverage with the full reading on a common ordered scale starting at zero. -/

def covers (p : Person) (start : Nat) (night : Nat) := p=«shimon-bar-yochai» ∧ start≤night

def whole (start : Nat) := start=0

def attribution12 : List String := ["א\"ר", "יוחנן", "וכולן", "מקרא", "אחד", "דרשו", "ותכתב", "אסתר", "המלכה", "ומרדכי", "היהודי", "את", "כל", "תוקף", "מאן", "דאמר", "כולה", "תוקפו", "של", "אחשורוש"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution12.drop 1).take 1 = ["יוחנן"]) else
  false

theorem coverageRelation (start : Nat) (night : Nat) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (whole start → covers «shimon-bar-yochai» start night) := by
  refine ⟨by decide, ?_⟩
  unfold covers whole at *
  grind

theorem strictExtension (night : Nat) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    ((∃ n, covers «shimon-bar-yochai» n night ∧ n≠0) ↔ 0<night) := by
  refine ⟨by decide, ?_⟩
  unfold covers
  constructor
  · rintro ⟨n,h,k⟩; grind
  · intro h; exact ⟨night,by grind⟩

end Talmud.NightStart
