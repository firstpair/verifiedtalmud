import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.InvisiblePenalty
open Catalog
set_option autoImplicit false

def alternative (p : Person) (i d l : Prop) := p=«rav-nahman-b-yitzhak» ∧ ((l ↔ i ∨ d))

def attribution5 : List String := ["לימא", "כתנאי", "המטמא", "והמדמע", "והמנסך", "אחד", "שוגג", "ואחד", "מזיד", "חייב", "דברי", "ר\"מ", "רבי", "יהודה", "אומר", "בשוגג", "פטור", "במזיד", "חייב"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution5.drop 10).take 2 = ["דברי", "ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution5.drop 12).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem contrast (i a b : Prop) (h : alternative «rav-nahman-b-yitzhak» i True a) (k : alternative «rav-nahman-b-yitzhak» i False b) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((a ∧ ¬b) ↔ ¬i) := by
  refine ⟨by decide, ?_⟩
  unfold alternative at *
  grind

theorem recovery (i d l : Prop) (h : alternative «rav-nahman-b-yitzhak» i d l) (x : ¬i) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (d ↔ l) := by
  refine ⟨by decide, ?_⟩
  unfold alternative at *
  grind

end Talmud.InvisiblePenalty
