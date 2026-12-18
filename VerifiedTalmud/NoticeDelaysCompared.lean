import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NoticeDelaysCompared
open Catalog

/- SOURCE: Bava Kamma 112b:15–17.
MODELING: For the ordinary case corrected in the Gemara, index the Tuesday dispatch, Wednesday return and Thursday appearance on successive days. Do not generalize the exceptional twelve-month delay. -/

def ordinary (sent : Nat) (returned : Nat) (hearing : Nat) := returned=sent+1 ∧ hearing=returned+1

def attribution16 : List String := ["ואי", "מירחק", "ואיכא", "קרובים", "אי", "נמי", "איכא", "שיירתא", "דאזלי", "ואתו", "התם", "משהינן", "ליה", "תריסר", "ירחי", "שתא", "עד", "דאזלא", "ואתי", "שיירתא", "כי", "הא", "דרבינא", "שהא", "למר", "אחא", "תריסר", "ירחי", "שתא", "עד", "דאזלא", "ואתייא", "שיירתא", "מבי", "חוזאי"]

def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((attribution16.drop 22).take 1 = ["דרבינא"]) else
  if p = «mar-aha-bk112b» then decide ((attribution16.drop 24).take 2 = ["למר", "אחא"]) else
  false

theorem twoIntervals (sent : Nat) (returned : Nat) (hearing : Nat) : (participant «ravina-unspecified» = true ∧
     participant «mar-aha-bk112b» = true) ∧
    (ordinary sent returned hearing → hearing-sent=2 ∧ returned<hearing) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary at *
  grind

theorem noSpareDay (sent : Nat) (returned : Nat) (hearing : Nat) : (participant «ravina-unspecified» = true ∧
     participant «mar-aha-bk112b» = true) ∧
    (ordinary sent returned hearing → ∀ d, returned<d → hearing≤d) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary at *
  grind

end Talmud.NoticeDelaysCompared
