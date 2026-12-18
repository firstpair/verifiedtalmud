import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AppointmentBetweenEvents
open Catalog

/- SOURCE: Horayot 11a:6.
MODELING: Use the ordering in Rava's case and the contrast of Shimon's knowledge criterion with the sages' act criterion. Model promotion as permanent from its date here. -/

def knowledge (p : Person) (promotion : Nat) (notice : Nat) := p=«shimon-bar-yochai» ∧ promotion≤notice

def actRule (act : Nat) (promotion : Nat) := promotion≤act

def caseOrder (p : Person) (act : Nat) (promotion : Nat) (notice : Nat) := p=rava ∧ act<promotion ∧ promotion<notice

def attribution6 : List String := ["אמר", "רב", "זביד", "משמיה", "דרבא", "הכא", "במאי", "עסקינן", "כגון", "שאכל", "כזית", "חלב", "כשהוא", "הדיוט", "ונתמנה", "ואח\"כ", "נודע", "לו", "סלקא", "דעתך", "אמינא", "נייתי", "כשבה", "או", "שעירה", "קמ\"ל", "הניחא", "לר\"ש", "דאזל", "בתר", "ידיעה", "אלא", "לרבנן", "דאזלו", "בתר", "חטאה", "מאי", "איכא", "למימר"]

def participant (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((attribution6.drop 1).take 2 = ["רב", "זביד"]) else
  false

theorem statusDisagreement (act : Nat) (promotion : Nat) (notice : Nat) : (participant «rav-zevid» = true) ∧
    (caseOrder rava act promotion notice → knowledge «shimon-bar-yochai» promotion notice ∧ ¬actRule act promotion) := by
  refine ⟨by decide, ?_⟩
  unfold knowledge actRule caseOrder at *
  grind

theorem disagreementWindow (act : Nat) (promotion : Nat) (notice : Nat) : (participant «rav-zevid» = true) ∧
    (act≤notice → (¬(knowledge «shimon-bar-yochai» promotion notice ↔ actRule act promotion) ↔ act<promotion ∧ promotion≤notice)) := by
  refine ⟨by decide, ?_⟩
  unfold knowledge actRule at *
  grind

end Talmud.AppointmentBetweenEvents
