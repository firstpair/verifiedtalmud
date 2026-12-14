import VerifiedTalmud.Catalog
/-! 27b:5–6. A true flag means the sound heard came from the inner shofar. Let a and b be the original widths of the narrow and wide ends, and c and d their widths after the change. -/
namespace Talmud.ShofarWithinShofar
open Catalog

def paragraph5 : List String := ["ת\"ר", "גרדו", "בין", "מבפנים", "בין", "מבחוץ", "כשר", "גרדו", "והעמידו", "על", "גלדו", "כשר", "הניח", "שופר", "בתוך", "שופר", "אם", "קול", "פנימי", "שמע", "יצא", "ואם", "קול", "חיצון", "שמע", "לא", "יצא", "הפכו", "ותקע", "בו", "לא", "יצא"]
def paragraph6 : List String := ["אמר", "רב", "פפא", "לא", "תימא", "דהפכיה", "ככתונא", "אלא", "שהרחיב", "את", "הקצר", "וקיצר", "את", "הרחב", "מ\"ט", "כדרב", "מתנה", "דאמר", "רב", "מתנה", "(ויקרא", "כה,", "ט)", "והעברת", "דרך", "העברתו", "בעינן:"]

def words : List String := paragraph5 ++ paragraph6
abbrev fulfilled (inner : Bool) := inner

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 34).take 1 = ["פפא"]) else
  if p = «rav-matenah» then decide ((words.drop 48).take 1 = ["מתנה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 16).take 11 = ["אם", "קול", "פנימי", "שמע", "יצא", "ואם", "קול", "חיצון", "שמע", "לא", "יצא"]) ∧
    (fulfilled i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 40).take 6 = ["שהרחיב", "את", "הקצר", "וקיצר", "את", "הרחב"]) ∧
    (a < b → c = b → d = a → d < c) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShofarWithinShofar
