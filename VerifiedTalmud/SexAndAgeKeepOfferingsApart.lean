import VerifiedTalmud.Catalog
/-! 75b:10–12. The guilt offering is always male and the sin offering female. The first flag says the animals share a sex, the second that they look alike. Some guilt offerings are in their first year, and some two-year-old animals look one year old; animals of the same sex that look alike can mix. -/
namespace Talmud.SexAndAgeKeepOfferingsApart
open Catalog

def paragraph10 : List String := ["הכל", "יכולין", "להתערב", "כו':", "מ\"ש", "חטאת", "ואשם", "דהאי", "זכר", "והאי", "נקבה"]
def paragraph11 : List String := ["חטאת", "ועולה", "נמי", "איכא", "שעיר", "נשיא", "האי", "שיער", "והאי", "צמר"]
def paragraph12 : List String := ["פסח", "ואשם", "נמי", "לא", "מיערב", "האי", "בן", "שנה", "והאי", "בן", "שתי", "שנים", "איכא", "אשם", "נזיר", "ואשם", "מצורע", "ואיבעית", "אימא", "איכא", "בן", "שנה", "דמיחזי", "כבן", "שתי", "שנים", "ואיכא", "בן", "שתים", "דמיחזי", "כבן", "שנה:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev mayMix (sameSex sameLook : Bool) : Bool := sameSex && sameLook

theorem textualCase (l : Bool) :
    ((words.drop 5).take 6 = ["חטאת", "ואשם", "דהאי", "זכר", "והאי", "נקבה"]) ∧
    (mayMix false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    ((words.drop 40).take 7 = ["איכא", "בן", "שנה", "דמיחזי", "כבן", "שתי", "שנים"]) ∧
    (mayMix true true = true ∧ mayMix s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SexAndAgeKeepOfferingsApart
