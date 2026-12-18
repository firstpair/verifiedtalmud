import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CollateralExceptions
open Catalog

/- SOURCE: Arakhin 21a:5–11.
MODELING: Compare the ordinary sin and burnt offerings with Pappa’s two exceptions. The exceptional case is a nazirite for a sin offering and a mother after childbirth for a burnt offering. -/

def pledge (p : Person) (burnt : Prop) (exceptional : Prop) := p=«rav-pappa» ∧ ((burnt ∧ ¬exceptional) ∨ (¬burnt ∧ exceptional))

def attribution10 : List String := ["מאי", "ניהו", "דאקדמיה", "קרא", "והאמר", "רבא", "למקראה", "הקדימה", "הכתוב"]
def attribution11 : List String := ["אלא", "בעולת", "מצורע", "דתניא", "רבי", "ישמעאל", "בנו", "של", "רבי", "יהודה", "בן", "ברוקה", "אומר", "כשם", "שחטאתו", "ואשמו", "עיכבתו", "כך", "עולתו", "עיכבתו:"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution10.drop 4).take 2 = ["והאמר", "רבא"]) else
  if p = «yishmael-ben-yehuda-ben-beroka» then decide ((attribution11.drop 4).take 8 = ["רבי", "ישמעאל", "בנו", "של", "רבי", "יהודה", "בן", "ברוקה"]) else
  if p = «yehuda-ben-beroka» then decide ((attribution11.drop 8).take 4 = ["רבי", "יהודה", "בן", "ברוקה"]) else
  false

theorem criterion (burnt : Prop) (exceptional : Prop) : (participant «rava» = true ∧
     participant «yishmael-ben-yehuda-ben-beroka» = true ∧
     participant «yehuda-ben-beroka» = true) ∧
    (pledge «rav-pappa» (¬burnt) exceptional ↔ ¬pledge «rav-pappa» burnt exceptional) := by
  refine ⟨by decide, ?_⟩
  unfold pledge at *
  grind

theorem consequence (burnt : Prop) (exceptional : Prop) : (participant «rava» = true ∧
     participant «yishmael-ben-yehuda-ben-beroka» = true ∧
     participant «yehuda-ben-beroka» = true) ∧
    (pledge «rav-pappa» (¬burnt) (¬exceptional) ↔ pledge «rav-pappa» burnt exceptional) := by
  refine ⟨by decide, ?_⟩
  unfold pledge at *
  grind

end Talmud.CollateralExceptions
