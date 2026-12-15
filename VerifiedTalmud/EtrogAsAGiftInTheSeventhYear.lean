import VerifiedTalmud.Catalog
/-! 39a:4–5. One who buys a lulav in the Sabbatical Year receives the etrog as a gift, since he may not buy it. The flag marks the Sabbatical Year. Rav Huna: he includes the etrog’s price in the price of the lulav. -/
namespace Talmud.EtrogAsAGiftInTheSeventhYear
open Catalog

def paragraph4 : List String := ["מתני׳", "הלוקח", "לולב", "מחבירו", "בשביעית", "נותן", "לו", "אתרוג", "במתנה", "לפי", "שאין", "רשאי", "ללוקחו", "בשביעית:"]
def paragraph5 : List String := ["גמ׳", "לא", "רצה", "ליתן", "לו", "במתנה", "מהו", "אמר", "רב", "הונא", "מבליע", "ליה", "דמי", "אתרוג", "בלולב", "וליתיב", "ליה", "בהדיא"]

def words : List String := paragraph4 ++ paragraph5
abbrev etrogAsGift (seventhYear : Bool) : Bool := seventhYear
abbrev price (p : Person) (lulav etrog : Nat) : Nat := if p = «rav-huna» then lulav + etrog else lulav

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 22).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 1).take 8 = ["הלוקח", "לולב", "מחבירו", "בשביעית", "נותן", "לו", "אתרוג", "במתנה"]) ∧
    (etrogAsGift s = s ∧ etrogAsGift true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l e : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 21).take 8 = ["אמר", "רב", "הונא", "מבליע", "ליה", "דמי", "אתרוג", "בלולב"]) ∧
    (price «rav-huna» l e = l + e) := by
  refine ⟨by decide, ?_⟩
  simp [price]

end Talmud.EtrogAsAGiftInTheSeventhYear
