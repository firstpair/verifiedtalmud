import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReciterCritique
open Catalog

/- SOURCE: Sotah 22a:7.
MODELING: Model Rabbi Yehoshua’s restriction to reciters who rule on the strength of memorized mishnayot. Teaching alone is not that conduct. -/

def critique (p : Person) (recites : Prop) (rulesFromText : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ recites ∧ rulesFromText

def attribution7 : List String := ["תנא", "התנאים", "מבלי", "עולם", "מבלי", "עולם", "ס\"ד", "אמר", "רבינא", "שמורין", "הלכה", "מתוך", "משנתן", "תניא", "נמי", "הכי", "א\"ר", "יהושע", "וכי", "מבלי", "עולם", "הן", "והלא", "מיישבי", "עולם", "הן", "שנאמר", "(חבקוק", "ג,", "ו)", "הליכות", "עולם", "לו", "אלא", "שמורין", "הלכה", "מתוך", "משנתן"]

def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((attribution7.drop 8).take 1 = ["רבינא"]) else
  if p = «habakkuk» then decide ((attribution7.drop 27).take 3 = ["(חבקוק", "ג,", "ו)"]) else
  false

theorem overbroadBlame (recites : Prop) (rulesFromText : Prop) : (participant «ravina-unspecified» = true ∧
     participant «habakkuk» = true) ∧
    (recites ∧ ¬critique «rabbi-yehoshua-b-hananyah» recites rulesFromText ↔ recites ∧ ¬rulesFromText) := by
  refine ⟨by decide, ?_⟩
  unfold critique at *
  grind

theorem teachingDistinction (recites : Prop) (rulesFromText : Prop) (teaches : Prop) : (participant «ravina-unspecified» = true ∧
     participant «habakkuk» = true) ∧
    (recites → ((teaches ↔ critique «rabbi-yehoshua-b-hananyah» recites rulesFromText) ↔ (teaches ↔ rulesFromText))) := by
  refine ⟨by decide, ?_⟩
  unfold critique at *
  grind

end Talmud.ReciterCritique
