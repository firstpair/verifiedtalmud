import VerifiedTalmud.Catalog
/-! 93b:6–9. Treat the three contributions as counts of coins. A common rate preserves their proportional stakes. Use positive coin count and strictly ordered unit values for inferior, old and new currency. No trading profit is needed. -/
namespace Talmud.CoinQualityAndProportionalShares
open Catalog

def paragraph6 : List String := ["הכי", "נמי", "קאמר", "במד\"א", "בשור", "לחרישה", "ועומד", "לחרישה", "אבל", "בשור", "לחרישה", "ועומד", "לטביחה", "נעשה", "כמי", "שלקח", "זה", "בשלו", "וזה", "בשלו", "ונתערבו", "זה", "נוטל", "לפי", "מעותיו", "וזה", "נוטל", "לפי", "מעותיו"]
def paragraph7 : List String := ["תנן", "וכן", "שלשה", "שהטילו", "לכיס", "פחתו", "או", "הותירו", "כך", "הן", "חולקין"]
def paragraph8 : List String := ["מאי", "לאו", "פחתו", "פחתו", "ממש", "הותירו", "הותירו", "ממש"]
def paragraph9 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לא", "הותירו", "זוזי", "חדתי", "פחתו", "אסתירא", "דצוניתא:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev value (units rate : Nat) := units * rate

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 49).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 52).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (a b c r : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 21).take 8 = ["זה", "נוטל", "לפי", "מעותיו", "וזה", "נוטל", "לפי", "מעותיו"] ∧
     (words.drop 30).take 4 = ["וכן", "שלשה", "שהטילו", "לכיס"]) ∧
    (value a r + value b r + value c r = value (a+b+c) r) := by
  refine ⟨by decide, ?_⟩
  simp [value,Nat.add_mul]

theorem consequence (n low old high : Nat) (hn : 0 < n) (lo : low < old) (hi : old < high) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 43).take 5 = ["פחתו", "ממש", "הותירו", "הותירו", "ממש"] ∧
     (words.drop 48).take 7 = ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה"] ∧
     (words.drop 56).take 6 = ["הותירו", "זוזי", "חדתי", "פחתו", "אסתירא", "דצוניתא:"]) ∧
    (value n low < value n old ∧ value n old < value n high) := by
  refine ⟨by decide, ?_⟩
  exact ⟨Nat.mul_lt_mul_of_pos_left lo hn, Nat.mul_lt_mul_of_pos_left hi hn⟩

end Talmud.CoinQualityAndProportionalShares
