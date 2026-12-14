import VerifiedTalmud.Catalog
/-! 25b:4–5. The first flag selects the explanation that gentiles are suspected of forbidden relations, the second that the woman is distinguished among men, so that they would not kill her. On the explanation from bloodshed she may be alone with them when distinguished; on the other she may not. The flag marks that her protection is with her, so bloodshed is not feared. The baraita still forbids seclusion, as the explanation from forbidden relations requires. The amora it supports, Rav Idi bar Avin, has two catalog entries and is not named. -/
namespace Talmud.DistinguishedButUnattractive
open Catalog

def paragraph4 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "אשה", "חשובה", "בין", "אנשים", "ושאינה", "חשובה", "בין", "הנשים"]
def paragraph5 : List String := ["תניא", "כוותיה", "דרב", "אידי", "בר", "אבין", "האשה", "אע\"פ", "שהשלום", "עמה", "לא", "תתייחד", "עמהן", "מפני", "שחשודין", "על", "העריות:"]

def words : List String := paragraph4 ++ paragraph5
abbrev forbidsSeclusion (sexualConcern distinguished : Bool) : Bool := sexualConcern || !distinguished
abbrev baraitaForbids (hasProtection : Bool) : Bool := true

theorem textualCase (d : Bool) :
    ((words.drop 4).take 4 = ["אשה", "חשובה", "בין", "אנשים"]) ∧
    (forbidsSeclusion true d = true ∧ (forbidsSeclusion false d = forbidsSeclusion true d ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    ((words.drop 22).take 3 = ["לא", "תתייחד", "עמהן"]) ∧
    (baraitaForbids p = forbidsSeclusion true p ∧ baraitaForbids true ≠ forbidsSeclusion false true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DistinguishedButUnattractive
