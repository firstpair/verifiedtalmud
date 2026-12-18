import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RawEggCount
open Catalog
set_option autoImplicit false

def eggs (p : Person) (n : Nat) (a b : Prop) := p=«rav-nahman-b-yitzhak» ∧ ((a ↔ 1≤n) ∧ (b ↔ 2≤n))

def attribution7 : List String := ["אמר", "רב", "חייא", "בר", "רב", "אשי", "אמר", "רב", "מערבין", "בבשר", "חי", "אמר", "רב", "שימי", "בר", "חייא", "מערבין", "בביצים", "חיות", "וכמה", "אמר", "רב", "נחמן", "בר", "יצחק", "(אחת)", "סיני", "אמר", "שתים:"]

def participant (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((attribution7.drop 1).take 5 = ["רב", "חייא", "בר", "רב", "אשי"]) else
  if p = «rav» then decide ((attribution7.drop 6).take 3 = ["אמר", "רב", "מערבין"]) else
  if p = «rav-shimi-b-hiyya» then decide ((attribution7.drop 12).take 4 = ["רב", "שימי", "בר", "חייא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((attribution7.drop 26).take 1 = ["סיני"]) else
  false

theorem separation (n : Nat) (a b : Prop) (x : eggs «rav-nahman-b-yitzhak» n a b) : (participant «rav-chiya-b-ashi» = true ∧
     participant «rav» = true ∧
     participant «rav-shimi-b-hiyya» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    ((a ∧ ¬b ↔ n=1) ∧ (b → a)) := by
  refine ⟨by decide, ?_⟩
  unfold eggs at *
  grind

theorem increment (n : Nat) (a b c d : Prop) (x : eggs «rav-nahman-b-yitzhak» n a b) (y : eggs «rav-nahman-b-yitzhak» (n+1) c d) : (participant «rav-chiya-b-ashi» = true ∧
     participant «rav» = true ∧
     participant «rav-shimi-b-hiyya» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    (c ∧ (d ↔ a)) := by
  refine ⟨by decide, ?_⟩
  unfold eggs at *
  grind

end Talmud.RawEggCount
