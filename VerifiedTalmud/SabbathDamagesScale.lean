import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SabbathDamagesScale
open Catalog

/- SOURCE: Bava Kamma 37a:19.
MODELING: For the ox with the stated split status, combine independent claims for Sabbath and weekday damage. Use exact units allowing a half award without rounding. -/

def award (p : Person) (weekday : Nat) (sabbath : Nat) (due : Nat) := p=«rabbi-yehudah-b-ilai» ∧ due+due=weekday+sabbath+sabbath

def attribution19 : List String := ["אמר", "רב", "אשי", "ת\"ש", "אמרו", "לפני", "רבי", "יהודה", "ה\"ז", "מועד", "לשבתות", "ואינו", "מועד", "לימות", "החול", "אמר", "להן", "לשבתות", "משלם", "נזק", "שלם", "לימות", "החול", "משלם", "חצי", "נזק"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution19.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem residualLiability (weekday : Nat) (sabbath : Nat) (due : Nat) : (participant «rav-ashi» = true) ∧
    (award «rabbi-yehudah-b-ilai» weekday sabbath due → (due=weekday+sabbath ↔ weekday=0)) := by
  refine ⟨by decide, ?_⟩
  unfold award at *
  grind

theorem reclassification (weekday : Nat) (sabbath : Nat) (due : Nat) : (participant «rav-ashi» = true) ∧
    (award «rabbi-yehudah-b-ilai» weekday sabbath due → 2≤weekday → award «rabbi-yehudah-b-ilai» (weekday-2) (sabbath+2) (due+1)) := by
  refine ⟨by decide, ?_⟩
  unfold award at *
  grind

end Talmud.SabbathDamagesScale
