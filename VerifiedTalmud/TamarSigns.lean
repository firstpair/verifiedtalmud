import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TamarSigns
open Catalog
set_option autoImplicit false

def available (p : Person) (a b c t : Nat) := p=«rabbi-elazar-b-pedat» ∧ (a≤t ∧ (t<b ∨ c≤t))

def attribution4 : List String := ["(בראשית", "לח,", "כה)", "היא", "מוצאת", "היא", "מיתוצאת", "מיבעי", "ליה", "א\"ר", "אלעזר", "לאחר", "שנמצאו", "סימניה", "בא", "סמאל", "וריחקן", "בא", "גבריאל", "וקירבן"]
def attribution5 : List String := ["היינו", "דכתיב", "(תהלים", "נו,", "א)", "למנצח", "על", "יונת", "אלם", "רחוקים", "לדוד", "מכתם", "א\"ר", "יוחנן", "משעה", "שנתרחקו", "סימניה", "נעשית", "כיונה", "אילמת", "לדוד", "מכתם", "שיצא", "ממנה", "דוד", "שהיה", "מך", "ותם", "לכל", "דבר", "אחר", "מכתם", "שהיתה", "מכתו", "תמה", "שנולד", "כשהוא", "מהול", "דבר", "אחר", "מכתם", "כשם", "שבקטנותו", "הקטין", "עצמו", "אצל", "מי", "שגדול", "ממנו", "ללמוד", "תורה", "כך", "בגדולתו"]

def participant (p : Person) : Bool :=
  if p = «samael-in-tamar-account» then decide ((attribution4.drop 15).take 1 = ["סמאל"]) else
  if p = «gabriel» then decide ((attribution4.drop 18).take 1 = ["גבריאל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 13).take 1 = ["יוחנן"]) else
  if p = «king-david» then decide ((attribution5.drop 23).take 2 = ["ממנה", "דוד"]) else
  if p = «tamar» then decide ((attribution5.drop 17).take 3 = ["נעשית", "כיונה", "אילמת"]) else
  false

theorem interruption (a b c t : Nat) (y : a≤t) : (participant «samael-in-tamar-account» = true ∧
     participant «gabriel» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «king-david» = true ∧
     participant «tamar» = true) ∧
    (¬ available «rabbi-elazar-b-pedat» a b c t ↔ b≤t ∧ t<c) := by
  refine ⟨by decide, ?_⟩
  unfold available at *
  grind

theorem recovery (a b c u v : Nat) (x : ¬ available «rabbi-elazar-b-pedat» a b c u) (y : available «rabbi-elazar-b-pedat» a b c v) (h : a≤u) (k : u<v) : (participant «samael-in-tamar-account» = true ∧
     participant «gabriel» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «king-david» = true ∧
     participant «tamar» = true) ∧
    (b≤u ∧ u<c ∧ c≤v) := by
  refine ⟨by decide, ?_⟩
  unfold available at *
  grind

end Talmud.TamarSigns
