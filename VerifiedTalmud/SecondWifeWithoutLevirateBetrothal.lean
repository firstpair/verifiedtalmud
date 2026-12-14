import VerifiedTalmud.Catalog
/-! 18a:2–3. The first flag marks the mother as against the sister. The second marks the first clause, where his married wife died. Without levirate betrothal the second woman may enter levirate marriage, which holds in the model only if the bond does not bind. -/
namespace Talmud.SecondWifeWithoutLevirateBetrothal
open Catalog

def paragraph2 : List String := ["ה\"ה", "דאפי'", "באמה", "ואיידי", "דתנא", "רישא", "אשתו", "שמתה", "מותר", "באחותה", "דוקא", "באחותה", "אבל", "באמה", "לא", "דהויא", "לה", "איסורא", "דאורייתא", "תנא", "נמי", "סיפא", "מותר", "באחותה"]
def paragraph3 : List String := ["מתיב", "רב", "הונא", "בר", "חייא", "עשה", "בה", "מאמר", "ומת", "שניה", "חולצת", "ולא", "מתייבמת", "טעמא", "דעבד", "בה", "מאמר", "הא", "לא", "עבד", "בה", "מאמר", "שניה", "נמי", "יבומי", "מייבמה", "ואי", "אמרת", "יש", "זיקה", "הויא", "לה", "צרת", "אשת", "אחיו", "שלא", "היה", "בעולמו", "בזיקה"]

def words : List String := paragraph2 ++ paragraph3
abbrev allowed (mother marriedWifeDied : Bool) := !(mother && marriedWifeDied)
abbrev levirate (betrothal bondBinds : Bool) := !betrothal && !bondBinds

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chiya» then decide ((words.drop 25).take 4 = ["רב", "הונא", "בר", "חייא"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «rav-huna-b-chiya» = true ∧
     (words.drop 10).take 9 = ["דוקא", "באחותה", "אבל", "באמה", "לא", "דהויא", "לה", "איסורא", "דאורייתא"]) ∧
    (allowed m w = false ↔ m = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence (z : Bool) :
    (inPassage «rav-huna-b-chiya» = true ∧
     (words.drop 41).take 9 = ["הא", "לא", "עבד", "בה", "מאמר", "שניה", "נמי", "יבומי", "מייבמה"] ∧
     (words.drop 50).take 4 = ["ואי", "אמרת", "יש", "זיקה"]) ∧
    (levirate false z = true ↔ z = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.SecondWifeWithoutLevirateBetrothal
