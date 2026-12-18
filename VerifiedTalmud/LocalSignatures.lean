import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LocalSignatures
open Catalog

/- SOURCE: Gittin 11a:6–8.
MODELING: Use the reported exceptional documents under Shimon ben Gamliel's location distinction. Compare a proposed uniform prohibition. -/

def location (p : Person) (localSigning : Prop) (accepted : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (accepted ↔ ¬localSigning)

def decree (accepted : Prop) := ¬accepted

def attribution6 : List String := ["תניא", "אמר", "ר'", "אלעזר", "בר'", "יוסי", "כך", "אמר", "ר\"ש", "לחכמים", "בצידן", "לא", "נחלקו", "ר\"ע", "וחכמים", "על", "כל", "השטרות", "העולין", "בערכאות", "של", "עובדי", "כוכבי'", "שאע\"פ", "שחותמיהן", "עובדי", "כוכבים", "כשרים", "ואפי'", "גיטי", "נשים", "ושחרורי", "עבדים", "לא", "נחלקו", "אלא", "בזמן", "שנעשו", "בהדיוט", "שר\"ע", "מכשיר", "וחכמים", "פוסלים", "חוץ", "מגיטי", "נשים", "ושחרורי", "עבדים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((attribution6.drop 3).take 3 = ["אלעזר", "בר'", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((attribution6.drop 8).take 2 = ["ר\"ש", "לחכמים"]) else
  if p = «rabbi-akiva» then decide ((attribution6.drop 13).take 2 = ["ר\"ע", "וחכמים"]) else
  false

theorem lossFromGeneralization (localSigning : Prop) (accepted : Prop) : (participant «rabbi-elazar-b-yose» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-akiva» = true) ∧
    (location «rabban-shimon-b-gamliel-(ii)» localSigning accepted → (¬decree accepted ↔ ¬localSigning)) := by
  refine ⟨by decide, ?_⟩
  unfold location decree at *
  grind

theorem crossingLocations (localSigning : Prop) (accepted : Prop) : (participant «rabbi-elazar-b-yose» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-akiva» = true) ∧
    (location «rabban-shimon-b-gamliel-(ii)» localSigning accepted → ∀ a : Prop, location «rabban-shimon-b-gamliel-(ii)» (¬localSigning) a → ¬(accepted ↔ a)) := by
  refine ⟨by decide, ?_⟩
  unfold location at *
  grind

end Talmud.LocalSignatures
