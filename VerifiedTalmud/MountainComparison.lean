import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MountainComparison
open Catalog
set_option autoImplicit false

def distinction (p : Person) (u l b : Prop) := p=«rabbi-shimon-b-lakish» ∧ (u ∧ (b → ¬l))

def attribution4 : List String := ["מתקיף", "לה", "רב", "אחא", "בריה", "דרב", "איקא", "ולר\"ל", "מי", "בעי", "קרא", "עד", "כאן", "לא", "קא", "שרי", "ר\"ל", "אלא", "בהמה", "אבל", "גברא", "בר", "קטלא", "הוא", "מידי", "דהוה", "אמשתחוה", "להר", "דהר", "מותר", "ועובדה", "בסייף"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((attribution4.drop 2).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem counter (u l b : Prop) (x : distinction «rabbi-shimon-b-lakish» u l b) (h : l) : (participant «rav-aha-b-rav-iqa» = true) ∧
    (u ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  unfold distinction at *
  grind

theorem mountain (b l : Prop) (x : distinction «rabbi-shimon-b-lakish» True True b) : (participant «rav-aha-b-rav-iqa» = true) ∧
    (distinction «rabbi-shimon-b-lakish» True l b ∧ ¬ distinction «rabbi-shimon-b-lakish» False l b) := by
  refine ⟨by decide, ?_⟩
  unfold distinction at *
  grind

end Talmud.MountainComparison
