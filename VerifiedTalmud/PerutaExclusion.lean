import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PerutaExclusion
open Catalog

/- SOURCE: Bava Metzia 27a:11–12.
MODELING: Use Abaye's equal practical result despite the two derivations. Restrict to failure of minimum value, allowing exact integer subunits. -/

def sages (value : Nat) (threshold : Nat) := value<threshold

def yehuda (p : Person) (value : Nat) (threshold : Nat) := p=«rabbi-yehudah-b-ilai» ∧ ¬threshold≤value

def attribution12 : List String := ["מאי", "בינייהו", "אמר", "אביי", "משמעות", "דורשין", "איכא", "בינייהו", "מר", "נפקא", "ליה", "מאשר", "תאבד", "ומר", "נפקא", "ליה", "מומצאתה"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution12.drop 2).take 3 = ["אמר", "אביי", "משמעות"]) else
  false

theorem equalScope (value : Nat) (threshold : Nat) : (participant «abaye» = true) ∧
    (sages value threshold ↔ yehuda «rabbi-yehudah-b-ilai» value threshold) := by
  refine ⟨by decide, ?_⟩
  unfold sages yehuda at *
  grind

theorem endingTheExemption (value : Nat) (threshold : Nat) (extra : Nat) : (participant «abaye» = true) ∧
    (yehuda «rabbi-yehudah-b-ilai» value threshold → (¬sages (value+extra) threshold ∧ ¬yehuda «rabbi-yehudah-b-ilai» (value+extra) threshold ↔ threshold-value≤extra)) := by
  refine ⟨by decide, ?_⟩
  unfold sages yehuda at *
  grind

end Talmud.PerutaExclusion
