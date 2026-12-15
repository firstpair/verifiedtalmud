import VerifiedTalmud.Catalog
/-! 67a:1. Measure in half-ris to represent seven and a half exactly. The equivalence establishes uniqueness as well as existence. In whole mil, stopping short of the full distance leaves at least fifteen half-ris. No particular booth spacing is inferred. -/
namespace Talmud.NinetyRisAndTheRouteLength
open Catalog

def words : List String := ["תשעים", "ריס", "שבעה", "ומחצה", "לכל", "מיל", "על", "כל", "סוכה", "וסוכה", "אומרין", "לו", "הרי", "מזון", "והרי", "מים", "ומלוין", "אותו", "מסוכה", "לסוכה", "חוץ", "מאחרון", "שבהן", "שאינו", "מגיע", "עמו", "לצוק", "אלא", "עומד", "מרחוק", "ורואה", "את", "מעשיו"]

abbrev route69 (mil : Nat) := 15 * mil = 2 * 90

theorem textualCase (d : Nat) :
    ((words.drop 0).take 6 = ["תשעים", "ריס", "שבעה", "ומחצה", "לכל", "מיל"]) ∧
    (route69 d ↔ d = 12) := by
  refine ⟨by decide, ?_⟩
  unfold route69
  omega

theorem consequence (d : Nat) :
    ((words.drop 2).take 4 = ["שבעה", "ומחצה", "לכל", "מיל"] ∧
     (words.drop 16).take 7 = ["ומלוין", "אותו", "מסוכה", "לסוכה", "חוץ", "מאחרון", "שבהן"]) ∧
    (d < 12 → 15 ≤ 180 - 15 * d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NinetyRisAndTheRouteLength
