import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LoomAnnualFigures
open Catalog
set_option autoImplicit false

def output (p : Person) (y f a : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (f=2*y*72*24 ∧ a=2*y*40*20)

def attribution15 : List String := ["פרוכת", "דתנן", "רבן", "שמעון", "בן", "גמליאל", "אומר", "משום", "רבי", "שמעון", "הסגן", "פרוכת", "עוביה", "טפח", "ועל", "שבעים", "ושנים", "נירים", "נארגת", "ועל", "כל", "נימה", "ונימה", "עשרים", "וארבעה", "חוטין", "ארכה", "ארבעים", "באמה", "ורחבה", "עשרים", "באמה", "ומשמונים", "ושתי", "רבוא", "נעשת", "ושתים", "עושים", "בשנה", "ושלש", "מאות", "כהנים", "מטבילין", "אותה:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-the-deputy» then decide ((attribution15.drop 8).take 3 = ["רבי", "שמעון", "הסגן"]) else
  false

theorem ratio (y f a : Nat) (h : output «rabban-shimon-b-gamliel-(ii)» y f a) : (participant «rabbi-shimon-the-deputy» = true) ∧
    (25 * f = 54 * a) := by
  refine ⟨by decide, ?_⟩
  unfold output at *
  grind

theorem compare (y f a z g b : Nat) (h : output «rabban-shimon-b-gamliel-(ii)» y f a) (k : output «rabban-shimon-b-gamliel-(ii)» z g b) : (participant «rabbi-shimon-the-deputy» = true) ∧
    ((a < b ↔ f+3456 ≤ g)) := by
  refine ⟨by decide, ?_⟩
  unfold output at *
  grind

end Talmud.LoomAnnualFigures
