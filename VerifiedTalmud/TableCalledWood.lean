import VerifiedTalmud.Catalog
/-! 97a:2–3. Resh Lakish exempts important vessels and Rabbi Yoḥanan does not. Measure in cubits as the verse states. -/
namespace Talmud.TableCalledWood
open Catalog

def paragraph2 : List String := ["וכי", "תימא", "עצי", "שיטים", "חשיבי", "ולא", "בטלי", "הניחא", "לריש", "לקיש", "דאמר", "לא", "שנו", "אלא", "בכלי", "אכסלגוס", "הבאים", "ממדינת", "הים", "אבל", "כלי", "מסמס", "חשיבי", "ולא", "בטלי", "שפיר", "אלא", "לרבי", "יוחנן", "דאמר", "כלי", "מסמס", "נמי", "בטלי", "מאי", "איכא", "למימר"]
def paragraph3 : List String := ["שאני", "שולחן", "דרחמנא", "קרייה", "עץ", "שנאמר", "(יחזקאל", "מא,", "כב)", "המזבח", "עץ", "שלש", "אמות", "גבוה", "ארכו", "שתים", "אמות", "ומקצעות", "לו", "וארכו", "וקירותיו", "עץ", "וידבר", "אלי", "זה", "השולחן", "אשר", "לפני", "ה'"]

def words : List String := paragraph2 ++ paragraph3
abbrev lakishNullified (important : Bool) := !important
abbrev yohananNullified (_important : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 1 = ["לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 1 = ["יוחנן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 6 = ["אבל", "כלי", "מסמס", "חשיבי", "ולא", "בטלי"]) ∧
    (lakishNullified i ≠ yohananNullified i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (h l : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 6 = ["שלש", "אמות", "גבוה", "ארכו", "שתים", "אמות"]) ∧
    (h = 3 → l = 2 → h = l + 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TableCalledWood
