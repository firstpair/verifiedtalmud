import VerifiedTalmud.Catalog

namespace Talmud.ArnonReportSequence
open Catalog

/- SOURCE: Berakhot 54b:1.
MODELING: Order the ark's approach, meeting of the mountains, observation, report and song in the narrative. Count discrete narrative steps, not historical dates. -/

def events (passing : Nat) (meeting : Nat) (seeing : Nat) (report : Nat) (song : Nat) := passing<meeting ∧ meeting<seeing ∧ seeing<report ∧ report<song

theorem mediatedResponse (passing : Nat) (meeting : Nat) (seeing : Nat) (report : Nat) (song : Nat) : events passing meeting seeing report song → passing+3≤report ∧ passing+4≤song := by
  unfold events at *
  grind

theorem minimumChronology (passing : Nat) (meeting : Nat) (seeing : Nat) (report : Nat) (song : Nat) : events passing meeting seeing report song → song=passing+4 → seeing-passing=song-seeing := by
  unfold events at *
  grind

end Talmud.ArnonReportSequence
