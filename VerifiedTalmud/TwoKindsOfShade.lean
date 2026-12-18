import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoKindsOfShade
open Catalog

/- SOURCE: Niddah 20b:23.
MODELING: Test whether a sunlit position with the object in hand shade can meet the intervening-light description. Assume hand shade implies local shade and no converse. -/

def specific (p : Person) (sun : Prop) (hand : Prop) := p=«rav-nachman-b-yaakov» ∧ sun ∧ hand

def mixed (sun : Prop) (shade : Prop) := sun ∧ shade

def attribution23 : List String := ["רבי", "בדיק", "לאור", "הנר", "רבי", "ישמעאל", "ברבי", "יוסף", "בדיק", "ביום", "המעונן", "ביני", "עמודי", "אמר", "רב", "אמי", "בר", "שמואל", "וכולן", "אין", "בודקין", "אותן", "אלא", "בין", "חמה", "לצל", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "בחמה", "ובצל", "ידו"]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution23.drop 0).take 2 = ["רבי", "בדיק"]) else
  if p = «rabbi-yishmael-son-of-rabbi-yosef» then decide ((attribution23.drop 4).take 4 = ["רבי", "ישמעאל", "ברבי", "יוסף"]) else
  if p = «rav-ami-bar-shmuel» then decide ((attribution23.drop 14).take 4 = ["רב", "אמי", "בר", "שמואל"]) else
  if p = «rabbah-b-avuha» then decide ((attribution23.drop 29).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem compatibility (sun : Prop) (shade : Prop) (hand : Prop) : (participant «rabi» = true ∧
     participant «rabbi-yishmael-son-of-rabbi-yosef» = true ∧
     participant «rav-ami-bar-shmuel» = true ∧
     participant «rabbah-b-avuha» = true) ∧
    ((hand → shade) → specific «rav-nachman-b-yaakov» sun hand → mixed sun shade) := by
  refine ⟨by decide, ?_⟩
  unfold specific mixed at *
  grind

theorem limit (sun : Prop) (shade : Prop) (hand : Prop) : (participant «rabi» = true ∧
     participant «rabbi-yishmael-son-of-rabbi-yosef» = true ∧
     participant «rav-ami-bar-shmuel» = true ∧
     participant «rabbah-b-avuha» = true) ∧
    (mixed sun shade ∧ ¬specific «rav-nachman-b-yaakov» sun hand ↔ sun ∧ shade ∧ ¬hand) := by
  refine ⟨by decide, ?_⟩
  unfold specific mixed at *
  grind

end Talmud.TwoKindsOfShade
