import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AtonementAnalogy
open Catalog

/- SOURCE: Keritot 7a:12.
MODELING: Use the proposed analogy attached to Rava's retraction only as an argument under examination. Repentance is a necessary condition for the compared offerings in this argument. -/

def baseline (repentance : Prop) (offering : Prop) := offering → repentance

def transfer (repentance : Prop) (offering : Prop) (day : Prop) := (offering → repentance) → (day → repentance)

def attribution12 : List String := ["והדר", "ביה", "רבא", "כדתניא", "יכול", "יהא", "יום", "הכיפורים", "מכפר", "על", "שבין", "ועל", "שאין", "שבין", "ודין", "הוא", "ומה", "חטאת", "ואשם", "מכפרין", "ויוה\"כ", "מכפר", "מה", "חטאת", "ואשם", "אין", "מכפרין", "אלא", "על", "השבין", "אף", "יוה\"כ", "אין", "מכפר", "אלא", "על", "השבין"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution12.drop 2).take 1 = ["רבא"]) else
  false

theorem necessaryRepentance (repentance : Prop) (offering : Prop) (day : Prop) : (participant «rava» = true) ∧
    (baseline repentance offering → transfer repentance offering day → ¬offering → day → repentance) := by
  refine ⟨by decide, ?_⟩
  unfold baseline transfer at *
  grind

theorem whatAWiderScopeDefeats (repentance : Prop) (offering : Prop) (day : Prop) : (participant «rava» = true) ∧
    (baseline repentance offering → day → ¬repentance → ¬offering ∧ ¬transfer repentance offering day) := by
  refine ⟨by decide, ?_⟩
  unfold baseline transfer at *
  grind

end Talmud.AtonementAnalogy
