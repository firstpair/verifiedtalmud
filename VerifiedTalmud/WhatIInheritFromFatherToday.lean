import VerifiedTalmud.Catalog
/-! 16a:20. The first flag marks a sale of what comes to him today, the second that it comes from his father; out of respect for his father the sale stands. The first flag marks today’s catch, the second the trap; Rabbi Yoḥanan explains the latter clause as valid for a catch of that day. -/
namespace Talmud.WhatIInheritFromFatherToday
open Catalog

def words : List String := ["ומאי", "שנא", "רישא", "ומאי", "שנא", "סיפא", "אמר", "רבי", "יוחנן", "סיפא", "מה", "שאירש", "מאבא", "היום", "משום", "כבוד", "אביו", "מה", "שתעלה", "מצודתי", "היום"]

abbrev validSale (today fromFather : Bool) : Bool := today && fromFather
abbrev validCatch (today trap : Bool) : Bool := today && trap

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 7 = ["מה", "שאירש", "מאבא", "היום", "משום", "כבוד", "אביו"]) ∧
    (validSale true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 4 = ["מה", "שתעלה", "מצודתי", "היום"]) ∧
    (validCatch true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhatIInheritFromFatherToday
