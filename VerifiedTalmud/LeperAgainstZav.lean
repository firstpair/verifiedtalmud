import VerifiedTalmud.Catalog
/-! 67b:2. Aspects 0–2 are letting the hair grow, rending the garments and the ban on marital relations; 3–4 are defiling what he lies or sits on and an earthenware vessel by moving it. A leper alone has the first three. The aspects are as above. A zav defiles what he lies and sits on and an earthenware vessel by moving it, which a leper does not. -/
namespace Talmud.LeperAgainstZav
open Catalog

def words : List String := ["מאי", "חומריה", "דמצורע", "מזב", "שכן", "טעון", "פריעה", "ופרימה", "ואסור", "בתשמיש", "המטה", "אדרבה", "זב", "חמור", "שכן", "מטמא", "משכב", "ומושב", "ומטמא", "כלי", "חרס", "בהיסט"]

abbrev leperStricter (aspect : Nat) : Bool := decide (aspect < 3)

theorem textualCase  :
    ((words.drop 4).take 7 = ["שכן", "טעון", "פריעה", "ופרימה", "ואסור", "בתשמיש", "המטה"]) ∧
    (leperStricter 0 = true ∧ leperStricter 1 = true ∧ leperStricter 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["אדרבה", "זב", "חמור", "שכן", "מטמא", "משכב", "ומושב"]) ∧
    (leperStricter 3 = false ∧ leperStricter 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeperAgainstZav
