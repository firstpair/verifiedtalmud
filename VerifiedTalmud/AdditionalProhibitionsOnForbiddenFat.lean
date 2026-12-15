import VerifiedTalmud.Catalog
/-! 70a:8–9. Start with forbidden fat and select exactly one additional category. Do not combine the two examples. The pair records the two distinguishing grounds invoked in the argument, impurity and prohibition during life respectively. -/
namespace Talmud.AdditionalProhibitionsOnForbiddenFat
open Catalog

def paragraph8 : List String := ["אלא", "אמר", "רבא", "התורה", "אמרה", "יבא", "איסור", "נבילה", "ויחול", "על", "איסור", "חלב", "יבא", "איסור", "טריפה", "ויחול", "על", "איסור", "חלב"]
def paragraph9 : List String := ["וצריכי", "דאי", "אשמעינן", "נבילה", "משום", "דמטמיא", "אבל", "טריפה", "אימא", "לא", "ואי", "אשמעינן", "טריפה", "משום", "דאיסורה", "מחיים", "אבל", "נבילה", "אימא", "לא", "צריכא"]

def words : List String := paragraph8 ++ paragraph9
abbrev countRules (carcass tereifa : Bool) := 1 + (carcass || tereifa).toNat
abbrev distinctive (carcass : Bool) := (carcass,!carcass)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אלא", "אמר", "רבא"] ∧
     (words.drop 5).take 7 = ["יבא", "איסור", "נבילה", "ויחול", "על", "איסור", "חלב"] ∧
     (words.drop 12).take 7 = ["יבא", "איסור", "טריפה", "ויחול", "על", "איסור", "חלב"]) ∧
    (countRules c (!c) = 2) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 22).take 3 = ["נבילה", "משום", "דמטמיא"] ∧
     (words.drop 31).take 4 = ["טריפה", "משום", "דאיסורה", "מחיים"]) ∧
    (distinctive true = (true,false) ∧ distinctive false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdditionalProhibitionsOnForbiddenFat
