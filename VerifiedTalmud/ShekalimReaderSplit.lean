import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ShekalimReaderSplit
open Catalog

/- SOURCE: Megillah 29b:29.
MODELING: Model Isaac Nappaha's six readers up to Ki Tissa and one from that boundary. Test redistributing the seven while preserving at least one for each portion. Abaye's response falls beyond this side. -/

def plan (p : Person) (weekly : Nat) (special : Nat) (total : Nat) := p=«rabbi-yitzhak-nappaha» ∧ weekly=6 ∧ special=1 ∧ total=weekly+special

def attribution29 : List String := ["איתמר", "חל", "להיות", "בואתה", "תצוה", "אמר", "רבי", "יצחק", "נפחא", "קרו", "שיתא", "מואתה", "תצוה", "עד", "כי", "תשא", "וחד", "מכי", "תשא", "עד", "ועשית", "אמר", "אביי"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution29.drop 19).take 4 = ["עד", "ועשית", "אמר", "אביי"]) else
  false

theorem maximalWeeklyShare (weekly : Nat) (special : Nat) (total : Nat) : (participant «abaye» = true) ∧
    (plan «rabbi-yitzhak-nappaha» weekly special total → ∀ u v, 0<v → u+v=total → u≤weekly) := by
  refine ⟨by decide, ?_⟩
  unfold plan at *
  grind

theorem tradeoff (weekly : Nat) (special : Nat) (total : Nat) : (participant «abaye» = true) ∧
    (plan «rabbi-yitzhak-nappaha» weekly special total → ∀ u v, special<v → u+v=total → weekly-u=v-special ∧ u≤5) := by
  refine ⟨by decide, ?_⟩
  unfold plan at *
  grind

end Talmud.ShekalimReaderSplit
