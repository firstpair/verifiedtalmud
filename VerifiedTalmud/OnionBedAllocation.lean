import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OnionBedAllocation
open Catalog

/- SOURCE: Chullin 137a:16.
MODELING: Count separate peah designations for a positive number of onion beds among vegetables. The sages' single designation covers them all. No amount of produce is specified. -/

def separate (p : Person) (beds : Nat) (designations : Nat) := p=«rabbi-yose-b-chalafta» ∧ beds>0 ∧ designations=beds

def joint (beds : Nat) (designations : Nat) := beds>0 ∧ designations=1

def attribution16 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "אף", "אנן", "נמי", "תנינא", "מלבנות", "בצלים", "שבין", "הירק", "ר'", "יוסי", "אומר", "פאה", "מכל", "אחד", "ואחד", "וחכמים", "אומרים", "מאחת", "על", "הכל:"]

def participant (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((attribution16.drop 0).take 3 = ["אמר", "ליה", "רבינא"]) else
  if p = «rav-ashi» then decide ((attribution16.drop 3).take 3 = ["לרב", "אשי", "אף"]) else
  false

theorem whenCompatible (beds : Nat) (designations : Nat) : (participant «ravina-(i)» = true ∧
     participant «rav-ashi» = true) ∧
    (separate «rabbi-yose-b-chalafta» beds designations ∧ joint beds designations ↔ beds=1 ∧ designations=1) := by
  refine ⟨by decide, ?_⟩
  unfold separate joint at *
  grind

theorem additionalBeds (beds : Nat) (designations : Nat) (extra : Nat) : (participant «ravina-(i)» = true ∧
     participant «rav-ashi» = true) ∧
    (separate «rabbi-yose-b-chalafta» beds designations → separate «rabbi-yose-b-chalafta» (beds+extra) (designations+extra) ∧ joint (beds+extra) 1) := by
  refine ⟨by decide, ?_⟩
  unfold separate joint at *
  grind

end Talmud.OnionBedAllocation
