import VerifiedTalmud.Catalog
/-! 29b:1–2. The proposed asymmetry would allow sanctity of value to lapse while retaining inherent sanctity. The two tests differ only if one declines to extend expiration to both. Take the two cases to involve value alone. Model a rise in rank as no harder than a fall. The ensuing challenge to Bar Padda is met by Rav Pappa by distinguishing delayed dedication where no competing dedication starts now. -/
namespace Talmud.WhichSanctityCanExpire
open Catalog

def paragraph1 : List String := ["היינו", "דאיצטריך", "ליה", "לתנא", "למיתנא", "תרתי", "דסלקא", "דעתך", "אמינא", "קדושת", "הגוף", "לא", "פקעה", "בכדי", "קדושת", "דמים", "פקעה", "בכדי", "אמטו", "להכי", "תנא", "תרתי"]
def paragraph2 : List String := ["אלא", "אי", "אמרת", "אידי", "ואידי", "קדושת", "דמים", "למה", "לי", "למיתנא", "תרתי", "השתא", "יש", "לומר", "מקדושה", "חמורה", "לקדושה", "קלה", "פקעה", "מקדושה", "קלה", "לקדושה", "חמורה", "צריכא", "למימר"]

def words : List String := paragraph1 ++ paragraph2
def context29bp3 : List String := ["לימא", "תיהוי", "תיובתא", "דבר", "פדא", "דאמר", "לא", "פקעה", "קדושה", "בכדי"]
def context29bp4 : List String := ["אמר", "רב", "פפא", "אמר", "לך", "בר", "פדא", "הכי", "קאמר", "אם", "לא", "אמר", "מעכשיו", "שלמים", "לאחר", "ל'", "יום", "עולה", "הוי"]
def expires (inherent general : Bool) := !inherent || general
def change (first second : Nat) (expiresByTime : Bool) :=
  expiresByTime = true ∨ first ≤ second
def inPassage (p : Person) : Bool :=
  if p = «bar-padda» then decide ((context29bp3.drop 3).take 2 = ["דבר", "פדא"]) else
  if p = «rav-pappa» then decide ((context29bp4.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (g : Bool) :
    ((words.drop 9).take 5 = ["קדושת", "הגוף", "לא", "פקעה", "בכדי"] ∧
     (words.drop 14).take 4 = ["קדושת", "דמים", "פקעה", "בכדי"]) ∧
    (expires false g ≠ expires true g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a b : Nat) (e : Bool) :
    (inPassage «bar-padda» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 25).take 4 = ["אידי", "ואידי", "קדושת", "דמים"] ∧
     (words.drop 36).take 5 = ["מקדושה", "חמורה", "לקדושה", "קלה", "פקעה"] ∧
     (words.drop 41).take 6 = ["מקדושה", "קלה", "לקדושה", "חמורה", "צריכא", "למימר"]) ∧
    (((context29bp4.drop 9).take 10 = ["אם", "לא", "אמר", "מעכשיו", "שלמים", "לאחר", "ל'", "יום", "עולה", "הוי"]) ∧ (b < a → change a b e → change b a e ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> simp [change] <;> omega

end Talmud.WhichSanctityCanExpire
