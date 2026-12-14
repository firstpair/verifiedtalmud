import VerifiedTalmud.Catalog
/-! 128b:4–6. A true flag marks a ruling that follows Rabbi Yehuda, as Rava reads the first opinion. Rabbi Yoḥanan follows the Rabbis. Let n be the number of sons at the time of division. Rava’s qualification about later sons affects only which n is used. -/
namespace Talmud.FirstbornCredibilityDispute
open Catalog

def paragraph4 : List String := ["מתקיף", "לה", "רבא", "האי", "נאמן", "ואינו", "נאמן", "יירש", "ולא", "יירש", "מבעיא", "ליה"]
def paragraph5 : List String := ["אלא", "אמר", "רבא", "הכי", "קאמר", "האומר", "על", "תינוק", "בין", "הבנים", "בכור", "הוא", "נאמן", "כר'", "יהודה", "ור'", "יוחנן", "אמר", "אינו", "נאמן", "כרבנן:"]
def paragraph6 : List String := ["שלח", "ליה", "ר'", "אבא", "לרב", "יוסף", "בר", "חמא", "האומר", "תטול", "אשתי", "כאחד", "מן", "הבנים", "נוטלת", "כאחד", "מן", "הבנים", "אמר", "רבא", "ובנכסים", "של", "עכשיו", "ובבנים", "הבאין", "לאחר", "מכאן:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev believed (followsYehuda : Bool) := followsYehuda

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 1 = ["יהודה"]) else
  if p = «rabbi-abba» then decide ((words.drop 36).take 1 = ["אבא"]) else
  if p = «rav-yosef-b-chama» then decide ((words.drop 38).take 3 = ["יוסף", "בר", "חמא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     (words.drop 17).take 10 = ["האומר", "על", "תינוק", "בין", "הבנים", "בכור", "הוא", "נאמן", "כר'", "יהודה"]) ∧
    (believed a ≠ believed b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (k n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     (words.drop 42).take 9 = ["תטול", "אשתי", "כאחד", "מן", "הבנים", "נוטלת", "כאחד", "מן", "הבנים"]) ∧
    (k = n + 1 → n < k ∧ k - n = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FirstbornCredibilityDispute
