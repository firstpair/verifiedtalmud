import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RoyalAllowances
open Catalog
set_option autoImplicit false

def scrolls (p : Person) (k : Prop) (n : Nat) := p=«rava» ∧ (1≤n ∧ (k → 2≤n))

def attribution19 : List String := ["אמר", "(רבא)", "אף", "על", "פי", "שהניחו", "לו", "אבותיו", "לאדם", "ספר", "תורה", "מצוה", "לכתוב", "משלו", "שנאמר", "(דברים", "לא,", "יט)", "ועתה", "כתבו", "לכם", "את", "השירה", "איתיביה", "אביי", "וכותב", "לו", "ספר", "תורה", "לשמו", "שלא", "יתנאה", "בשל", "אחרים", "מלך", "אין", "הדיוט", "לא"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution19.drop 24).take 1 = ["אביי"]) else
  false

theorem difference (n : Nat) : (participant «abaye» = true) ∧
    ((scrolls «rava» False n ∧ ¬scrolls «rava» True n) ↔ n=1) := by
  refine ⟨by decide, ?_⟩
  unfold scrolls at *
  grind

theorem addition (n : Nat) (x : scrolls «rava» False n) : (participant «abaye» = true) ∧
    (scrolls «rava» True (n+1) ∧ (¬scrolls «rava» True n ↔ n=1)) := by
  refine ⟨by decide, ?_⟩
  unfold scrolls at *
  grind

end Talmud.RoyalAllowances
