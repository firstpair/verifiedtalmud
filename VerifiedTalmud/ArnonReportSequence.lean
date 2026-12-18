import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ArnonReportSequence
open Catalog

/- SOURCE: Berakhot 54b:1.
MODELING: Order the ark's approach, meeting of the mountains, observation, report and song in the narrative. Count discrete narrative steps, not historical dates. -/

def events (passing : Nat) (meeting : Nat) (seeing : Nat) (report : Nat) (song : Nat) := passing<meeting ∧ meeting<seeing ∧ seeing<report ∧ report<song

def attribution1 : List String := ["עבדי", "להון", "נקירותא", "וטשו", "בהון", "אמרי", "כי", "חלפי", "ישראל", "הכא", "נקטלינון", "ולא", "הוו", "ידעי", "דארון", "הוה", "מסגי", "קמייהו", "דישראל", "והוה", "ממיך", "להו", "טורי", "מקמייהו", "כיון", "דאתא", "ארון", "אדבקו", "טורי", "בהדי", "הדדי", "וקטלינון", "ונחת", "דמייהו", "לנחלי", "ארנון", "כי", "אתו", "את", "והב", "חזו", "דמא", "דקא", "נפיק", "מביני", "טורי", "אתו", "ואמרי", "להו", "לישראל", "ואמרו", "שירה", "היינו", "דכתיב", "(במדבר", "כא,", "טו)", "ואשד", "הנחלים", "אשר", "נטה", "לשבת", "ער", "ונשען", "לגבול", "מואב."]

def participant (p : Person) : Bool :=
  if p = «et-at-arnon» then decide ((attribution1.drop 38).take 1 = ["את"]) else
  if p = «hev-at-arnon» then decide ((attribution1.drop 39).take 1 = ["והב"]) else
  false

theorem mediatedResponse (passing : Nat) (meeting : Nat) (seeing : Nat) (report : Nat) (song : Nat) : (participant «et-at-arnon» = true ∧
     participant «hev-at-arnon» = true) ∧
    (events passing meeting seeing report song → passing+3≤report ∧ passing+4≤song) := by
  refine ⟨by decide, ?_⟩
  unfold events at *
  grind

theorem minimumChronology (passing : Nat) (meeting : Nat) (seeing : Nat) (report : Nat) (song : Nat) : (participant «et-at-arnon» = true ∧
     participant «hev-at-arnon» = true) ∧
    (events passing meeting seeing report song → song=passing+4 → seeing-passing=song-seeing) := by
  refine ⟨by decide, ?_⟩
  unfold events at *
  grind

end Talmud.ArnonReportSequence
