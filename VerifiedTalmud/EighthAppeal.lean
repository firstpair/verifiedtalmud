import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EighthAppeal
open Catalog

/- SOURCE: Sotah 10b:15.
MODELING: Within the homily on Absalom count one appeal per chamber and allow either account of the last appeal. The two last-appeal explanations are alternatives. -/

def appeals (p : Person) (chambers : Nat) (remaining : Nat) (other : Nat) := p=«absalom» ∧ chambers=7 ∧ chambers+remaining+other=8

def attribution15 : List String := ["(שמואל", "ב", "יט,", "א)", "וירגז", "המלך", "ויעל", "על", "עליית", "השער", "ויבך", "וכה", "אמר", "בלכתו", "בני", "אבשלום", "בני", "בני", "[אבשלום]", "מי", "יתן", "מותי", "אני", "תחתיך", "אבשלום", "בני", "בני", "והמלך", "לאט", "את", "פניו", "ויזעק", "המלך", "קול", "גדול", "בני", "אבשלום", "אבשלום", "בני", "בני", "הני", "תמניא", "בני", "למה", "שבעה", "דאסקיה", "משבעה", "מדורי", "גיהנם", "ואידך", "איכא", "דאמרי", "דקריב", "רישיה", "לגבי", "גופיה", "ואיכא", "דאמרי", "דאייתיה", "לעלמא", "דאתי"]

def participant (p : Person) : Bool :=
  if p = «king-david» then decide ((attribution15.drop 4).take 2 = ["וירגז", "המלך"]) else
  false

theorem noDoubleCount (chambers : Nat) (remaining : Nat) (other : Nat) : (participant «king-david» = true) ∧
    (appeals «absalom» chambers remaining other → remaining=0 ∨ other=0) := by
  refine ⟨by decide, ?_⟩
  unfold appeals at *
  grind

theorem residualAlternative (chambers : Nat) (remaining : Nat) (other : Nat) : (participant «king-david» = true) ∧
    (appeals «absalom» chambers remaining other → (remaining=0 ↔ other=1)) := by
  refine ⟨by decide, ?_⟩
  unfold appeals at *
  grind

end Talmud.EighthAppeal
