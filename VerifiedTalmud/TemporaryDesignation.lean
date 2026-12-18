import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TemporaryDesignation
open Catalog

/- SOURCE: Sanhedrin 64a:19–20.
MODELING: Model only designation. Rava distinguishes a temporary designation from a permanent one. The ordering of the two tests follows the translation. -/

def temporaryDesignation (p : Person) (appointed : Prop) (permanent : Prop) := p=rava ∧ (appointed ∧ ¬(appointed ∧ permanent))

def attribution19 : List String := ["אמר", "אביי", "רבי", "אלעזר", "בר'", "שמעון", "ור'", "חנינא", "בן", "אנטיגנוס", "אמרו", "דבר", "אחד", "רבי", "אלעזר", "בר'", "שמעון", "הא", "דאמרן", "רבי", "חנינא", "בן", "אנטיגנוס", "דתניא", "רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "מפני", "מה", "תפסה", "תורה", "לשון", "מולך", "כל", "שהמליכוהו", "עליהם", "אפי'", "צרור", "ואפי'", "קיסם"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution19.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((attribution19.drop 1).take 5 = ["אביי", "רבי", "אלעזר", "בר'", "שמעון"]) else
  if p = «rabbi-hanina-b-antigonos» then decide ((attribution19.drop 6).take 4 = ["ור'", "חנינא", "בן", "אנטיגנוס"]) else
  false

theorem criterion (appointed : Prop) (permanent : Prop) : (participant «abaye» = true ∧
     participant «rabbi-elazar-b-shimon» = true ∧
     participant «rabbi-hanina-b-antigonos» = true) ∧
    (temporaryDesignation rava appointed permanent ↔ appointed ∧ ¬permanent) := by
  refine ⟨by decide, ?_⟩
  unfold temporaryDesignation at *
  grind

theorem consequence (appointed : Prop) (permanent : Prop) : (participant «abaye» = true ∧
     participant «rabbi-elazar-b-shimon» = true ∧
     participant «rabbi-hanina-b-antigonos» = true) ∧
    (¬temporaryDesignation rava appointed permanent ↔ (appointed → permanent)) := by
  refine ⟨by decide, ?_⟩
  unfold temporaryDesignation at *
  grind

end Talmud.TemporaryDesignation
