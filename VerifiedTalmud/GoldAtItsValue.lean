import VerifiedTalmud.Catalog
/-! 67a:3. Let v be the appraised value and r the amount recorded for the bride. Let d be the loss through wear. Silver utensils lose value and gold ones do not. -/
namespace Talmud.GoldAtItsValue
open Catalog

def words : List String := ["אמר", "רב", "שמן", "בר", "אבא", "אמר", "ר'", "יוחנן", "הכניסה", "לו", "זהב", "שמין", "אותו", "והרי", "הוא", "כשוויו", "מיתיבי", "הזהב", "הרי", "הוא", "ככלים", "מאי", "לאו", "ככלים", "של", "כסף", "דפחתי", "לא", "ככלים", "של", "זהב", "דלא", "פחתי", "א\"כ", "ככליו", "מיבעי", "ליה"]

def inPassage (p : Person) : Bool :=
  if p = «rav-shemen-bar-abba» then decide ((words.drop 2).take 3 = ["שמן", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase (r v : Nat) :
    (inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 5 = ["שמין", "אותו", "והרי", "הוא", "כשוויו"]) ∧
    (r = v → r - v = 0 ∧ v - r = 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d v : Nat) :
    (inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 10 = ["ככלים", "של", "כסף", "דפחתי", "לא", "ככלים", "של", "זהב", "דלא", "פחתי"]) ∧
    (0 < d → d ≤ v → v - d < v) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GoldAtItsValue
