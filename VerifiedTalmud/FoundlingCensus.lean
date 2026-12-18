import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FoundlingCensus
open Catalog

/- SOURCE: Yoma 84b:16.
MODELING: Model only the cited classification for sustenance as limited by Rav. Lineage is outside this test. Changes compare two hypothetical cities. -/

def support (p : Person) (israel : Nat) (other : Nat) := p=rav ∧ other≤israel

def attribution16 : List String := ["ומי", "אמר", "שמואל", "הכי", "והתנן", "מצא", "בה", "תינוק", "מושלך", "אם", "רוב", "כותיים", "כותי", "ואם", "רוב", "ישראל", "ישראל", "מחצה", "על", "מחצה", "ישראל", "ואמר", "רב", "לא", "שנו", "אלא", "להחיותו", "אבל", "לייחסו", "לא"]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution16.drop 2).take 1 = ["שמואל"]) else
  false

theorem effectOfNewcomers (israel : Nat) (other : Nat) (increase : Nat) : (participant «shmuel-(amora)» = true) ∧
    (¬support rav israel other → (support rav (israel+increase) other ↔ other-israel≤increase)) := by
  refine ⟨by decide, ?_⟩
  unfold support at *
  grind

theorem fragileMajority (israel : Nat) (other : Nat) : (participant «shmuel-(amora)» = true) ∧
    (support rav israel other → (¬support rav israel (other+1) ↔ israel=other)) := by
  refine ⟨by decide, ?_⟩
  unfold support at *
  grind

end Talmud.FoundlingCensus
