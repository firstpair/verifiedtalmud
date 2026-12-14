import VerifiedTalmud.Catalog
/-! 109a:3–5. Code the two teachings as 1 and 2. He only assigns them. The baraita that follows reads the verse of a man without a redeemer as robbery of a convert. -/
namespace Talmud.ForgivingOneselfTheDebt
open Catalog

def paragraph3 : List String := ["אמאי", "נמחליה", "לנפשיה", "מי", "לא", "תנן", "מחל", "לו", "על", "הקרן", "ולא", "מחל", "לו", "על", "החומש", "אלמא", "בר", "מחילה", "הוא"]
def paragraph4 : List String := ["אמר", "רבי", "יוחנן", "לא", "קשיא", "הא", "רבי", "יוסי", "הגלילי", "הא", "רבי", "עקיבא"]
def paragraph5 : List String := ["דתניא", "(במדבר", "ה,", "ח)", "ואם", "אין", "לאיש", "גואל", "להשיב", "האשם", "וכי", "יש", "אדם", "בישראל", "שאין", "לו", "גואלים", "אלא", "בגזל", "הגר", "הכתוב", "מדבר"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev view (p : Person) : Nat := if p = «rabbi-yose-hagelili» then 1 else if p = «rabbi-akiva» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 26).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 30).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 12 = ["אמר", "רבי", "יוחנן", "לא", "קשיא", "הא", "רבי", "יוסי", "הגלילי", "הא", "רבי", "עקיבא"]) ∧
    (view «rabbi-yose-hagelili» = 1 ∧ view «rabbi-akiva» = 2 ∧ view «rabbi-yose-hagelili» ≠ view «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 48).take 5 = ["אלא", "בגזל", "הגר", "הכתוב", "מדבר"]) ∧
    (view «rabbi-yochanan-b-napacha» = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForgivingOneselfTheDebt
