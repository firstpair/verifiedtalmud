import VerifiedTalmud.Catalog
/-! 48b:15–17. Track the tool distinction as an objection to this argument alone, holding the sheep’s instrument requirement fixed. Record the sequence of proposals for the restrictive word without treating the latter as the final resolution. -/
namespace Talmud.TheInstrumentObjectionToTheBirdInference
open Catalog

def paragraph15 : List String := ["אלא", "אותו", "בצפון", "ואין", "בן", "עוף", "בצפון", "דתניא", "יכול", "יהא", "בן", "עוף", "טעון", "צפון", "ודין", "הוא", "ומה", "בן", "צאן", "שלא", "קבע", "לו", "כהן", "קבע", "לו", "צפון", "בן", "עוף", "שקבע", "לו", "כהן", "אינו", "דין", "שיקבע", "לו", "צפון", "ת\"ל", "אותו"]
def paragraph16 : List String := ["מה", "לבן", "צאן", "שכן", "קבע", "לו", "כלי"]
def paragraph17 : List String := ["אלא", "אותו", "בצפון", "ואין", "פסח", "בצפון"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev proposed (priest : Bool) := priest
abbrev survives (priest tool : Bool) := proposed priest && tool
abbrev exclusions := ["בן עוף", "פסח"]

theorem textualCase (p t : Bool) :
    ((words.drop 26).take 10 = ["בן", "עוף", "שקבע", "לו", "כהן", "אינו", "דין", "שיקבע", "לו", "צפון"] ∧
     (words.drop 38).take 7 = ["מה", "לבן", "צאן", "שכן", "קבע", "לו", "כלי"]) ∧
    (proposed p ≠ survives p t ↔ p = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence  :
    ((words.drop 3).take 4 = ["ואין", "בן", "עוף", "בצפון"] ∧
     (words.drop 45).take 6 = ["אלא", "אותו", "בצפון", "ואין", "פסח", "בצפון"]) ∧
    (exclusions.head? = some "בן עוף" ∧ exclusions.getLast? = some "פסח") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheInstrumentObjectionToTheBirdInference
