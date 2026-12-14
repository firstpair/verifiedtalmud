import VerifiedTalmud.Catalog
/-! 103a:4–5. The acronyms give the order of wine, kiddush, time, lamp and havdala. Abaye puts time third and Rava fifth. Both schools put the light before the spices; Rava blessed the spices first. -/
namespace Talmud.OrderOfBlessingsAfterShabbat
open Catalog

def paragraph4 : List String := ["מאי", "הוי", "עלה", "אביי", "אמר", "יקזנ\"ה", "ורבא", "אמר", "יקנה\"ז", "והילכתא", "כרבא"]
def paragraph5 : List String := ["רב", "הונא", "בר", "יהודה", "איקלע", "לבי", "רבא", "אייתו", "לקמייהו", "מאור", "ובשמים", "בריך", "רבא", "אבשמים", "ברישא", "והדר", "אמאור", "א\"ל", "והא", "בין", "ב\"ש", "ובין", "בית", "הילל", "מאור", "ברישא", "והדר", "אבשמים"]

def words : List String := paragraph4 ++ paragraph5
def zemanPlace (rava : Bool) : Nat := if rava then 5 else 3
def halakha : Person := «rava»
abbrev objection (ravaLightFirst schoolsLightFirst : Bool) := schoolsLightFirst && !ravaLightFirst

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 3).take 2 = ["אביי", "אמר"]) else
  if p = «rava» then decide ((words.drop 6).take 2 = ["ורבא", "אמר"]) else
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 11).take 4 = ["רב", "הונא", "בר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-huna-bar-yehuda» = true ∧
     (words.drop 9).take 2 = ["והילכתא", "כרבא"]) ∧
    (zemanPlace false = 3 ∧ zemanPlace true = 5 ∧ halakha = «rava») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-huna-bar-yehuda» = true ∧
     (words.drop 35).take 4 = ["מאור", "ברישא", "והדר", "אבשמים"]) ∧
    (objection r true = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OrderOfBlessingsAfterShabbat
