import VerifiedTalmud.Catalog
/-! 22b:23–24. Let a and b be the two sums, c the cost of the sin offering and r the surplus. A true flag means he brought the offering from both sums together. -/
namespace Talmud.LostAtTheTimeOfSeparation
open Catalog

def paragraph23 : List String := ["אימא", "סיפ'", "המפריש", "מעות", "לחטאת", "ואבדו", "והפריש", "אחרים", "תחתיהם", "יביא", "מאלו", "ומאלו", "והשאר", "יפלו", "לנדבה", "טעמא", "מאלו", "ומאלו", "הא", "הביא", "מאחד", "מהן", "השני", "יוליכו", "לים", "המלח", "אתאן", "לרבי", "דאמר", "אבודה", "בשעת", "הפרשה", "מתה"]
def paragraph24 : List String := ["רישא", "רבנן", "וסיפא", "רבי", "הניחא", "לרב", "הונא", "דא\"ר", "הונא", "אמר", "רב"]

def words : List String := paragraph23 ++ paragraph24
abbrev toDeadSea (broughtFromBoth : Bool) := !broughtFromBoth

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 26).take 2 = ["אתאן", "לרבי"]) else
  if p = «rav-huna» then decide ((words.drop 38).take 2 = ["לרב", "הונא"]) else
  if p = «rav» then decide ((words.drop 42).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (a b c r : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 6 = ["יביא", "מאלו", "ומאלו", "והשאר", "יפלו", "לנדבה"]) ∧
    (a + b = c + r → r ≤ a + b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 33).take 4 = ["רישא", "רבנן", "וסיפא", "רבי"]) ∧
    (toDeadSea b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LostAtTheTimeOfSeparation
