import VerifiedTalmud.Catalog

namespace Talmud.HagraScroll
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:9:10.
MODELING: Hagra’s scroll was saved by a whole page. Compare the closing alternatives for an otherwise rejected scroll via its least and greatest error counts. These do not report actual counts. -/

def strictRescue (p : Person) (least : Nat) (worst : Nat) := p=«hagra-the-brother-of-rebbi-abba-b-bina» ∧ 4≤worst ∧ least=0

def lenientRescue (p : Person) (least : Nat) (worst : Nat) := p=«hagra-the-brother-of-rebbi-abba-b-bina» ∧ 4≤worst ∧ least<4

theorem unresolvedCases (least : Nat) (worst : Nat) : lenientRescue «hagra-the-brother-of-rebbi-abba-b-bina» least worst ∧ ¬strictRescue «hagra-the-brother-of-rebbi-abba-b-bina» least worst ↔ 4≤worst ∧ 1≤least ∧ least≤3 := by
  unfold strictRescue lenientRescue at *
  grind

theorem minimumSpread (least : Nat) (worst : Nat) : strictRescue «hagra-the-brother-of-rebbi-abba-b-bina» least worst → least+4≤worst := by
  unfold strictRescue at *
  grind

end Talmud.HagraScroll
