import VerifiedTalmud.Catalog
/-! 87b:13–14. Investments: 1 a Torah scroll (Rav Ḥisda), 2 a date palm whose fruit he eats (Rabba bar Rav Huna). Reish Lakish: only the profits of her youth, not wound payments; Rabbi Yoḥanan: even a wound (פציעה). The flag marks a wound payment. -/
namespace Talmud.SafeInvestmentAndTheFathersShare
open Catalog

def paragraph13 : List String := ["מאי", "סגולה", "רב", "חסדא", "אמר", "ספר", "תורה", "רבה", "בר", "רב", "הונא", "אמר", "דיקלא", "דאכיל", "מיניה", "תמרי"]
def paragraph14 : List String := ["וכן", "אמר", "ריש", "לקיש", "לא", "זכתה", "תורה", "לאב", "אלא", "שבח", "נעורים", "בלבד", "ורבי", "יוחנן", "אמר", "אפילו", "פציעה"]

def words : List String := paragraph13 ++ paragraph14
abbrev investment (p : Person) : Nat := if p = «rav-chisda» then 1 else if p = «rabbah-b-rav-huna» then 2 else 0
abbrev fatherTakes (p : Person) (wound : Bool) : Bool := if p = «rabbi-shimon-b-lakish» then !wound else if p = «rabbi-yochanan-b-napacha» then true else false

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 3 = ["רב", "חסדא", "אמר"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 7).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 4 = ["וכן", "אמר", "ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["מאי", "סגולה", "רב", "חסדא", "אמר", "ספר", "תורה"]) ∧
    (investment «rav-chisda» = 1 ∧ investment «rabbah-b-rav-huna» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 8 = ["לא", "זכתה", "תורה", "לאב", "אלא", "שבח", "נעורים", "בלבד"]) ∧
    (fatherTakes «rabbi-shimon-b-lakish» true = false ∧ fatherTakes «rabbi-yochanan-b-napacha» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SafeInvestmentAndTheFathersShare
