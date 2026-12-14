import VerifiedTalmud.Catalog
/-! 59b:8–9. The flags record that liquid came on the produce and that the owner welcomed it. The cancellation is stated to the agent before delivery. The flags record delivery and cancellation. -/
namespace Talmud.WrittenAndReadPut
open Catalog

def paragraph8 : List String := ["א\"ל", "שאני", "מחשבה", "דטומאה", "דכי", "מעשה", "דמי", "וכדרב", "פפא", "דרב", "פפא", "רמי", "כתיב", "כי", "יתן", "וקרינן", "כי", "יותן", "הא", "כיצד", "כי", "יותן", "דומיא", "דיתן", "מה", "יתן", "דניחא", "ליה", "אף", "יותן", "נמי", "דניחא", "ליה"]
def paragraph9 : List String := ["איתיביה", "רבי", "יוחנן", "לר\"ל", "השולח", "גט", "לאשתו", "והגיע", "בשליח", "או", "ששלח", "אחריו", "שליח", "ואמר", "לו", "גט", "שנתתי", "לך", "בטל", "הוא", "הרי", "זה", "בטל", "תיובתא", "דר\"ל", "תיובתא"]

def words : List String := paragraph8 ++ paragraph9
abbrev susceptible (wet welcome : Bool) := wet && welcome
abbrev effective (delivered cancelled : Bool) := delivered && !cancelled

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 7).take 2 = ["וכדרב", "פפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 1 = ["יוחנן"]) else
  false

theorem textualCase (w c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 9 = ["מה", "יתן", "דניחא", "ליה", "אף", "יותן", "נמי", "דניחא", "ליה"]) ∧
    (susceptible w c = true ↔ w = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 8 = ["גט", "שנתתי", "לך", "בטל", "הוא", "הרי", "זה", "בטל"]) ∧
    (effective d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WrittenAndReadPut
