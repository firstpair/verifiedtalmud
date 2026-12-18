import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BabylonBlessingCount
open Catalog
set_option autoImplicit false

def formulas (p : Person) (h m t : Nat) := p=«nebuchadnezzar» ∧ (h≤1 ∧ m≤2 ∧ t=3+h+min m 1)

def attribution21 : List String := ["דרש", "רב", "המנונא", "הרואה", "בבל", "הרשעה", "צריך", "לברך", "חמש", "ברכות", "ראה", "בבל", "אומר", "ברוך", "שהחריב", "בבל", "הרשעה", "ראה", "ביתו", "של", "נבוכדנצר", "אומר", "ברוך", "שהחריב", "ביתו", "של", "נבוכדנצר", "הרשע", "ראה", "גוב", "של", "אריות", "או", "כבשן", "האש", "אומר", "ברוך", "שעשה", "נסים", "לאבותינו", "במקום", "הזה", "ראה", "מרקוליס", "אומר", "ברוך", "שנתן", "ארך", "אפים", "לעוברי", "רצונו", "ראה", "מקום", "שנוטלין", "ממנו", "עפר", "אומר", "ברוך", "אומר", "ועושה", "גוזר", "ומקיים"]

def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution21.drop 1).take 2 = ["רב", "המנונא"]) else
  false

theorem complete (h m t : Nat) (x : formulas «nebuchadnezzar» h m t) : (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((t=5 ↔ h=1 ∧ 0<m)) := by
  refine ⟨by decide, ?_⟩
  unfold formulas at *
  grind

theorem shared (h m t : Nat) (x : formulas «nebuchadnezzar» h m t) : (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((t<3+h+m ↔ m=2) ∧ 3+h+m≤t+1) := by
  refine ⟨by decide, ?_⟩
  unfold formulas at *
  grind

end Talmud.BabylonBlessingCount
