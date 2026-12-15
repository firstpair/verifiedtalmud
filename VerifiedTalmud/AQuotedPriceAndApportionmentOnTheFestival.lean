import VerifiedTalmud.Catalog
/-! 28b:15. Model the permitted example as apportionment without the stated monetary request. This tests whether an arrangement fits the example. Hold division fixed and vary only the price stipulation. No particular method of apportionment is supplied here. -/
namespace Talmud.AQuotedPriceAndApportionmentOnTheFestival
open Catalog

def words : List String := ["מתני׳", "לא", "יאמר", "אדם", "לטבח", "שקול", "לי", "בדינר", "בשר", "אבל", "שוחט", "ומחלק", "ביניהם:"]

abbrev fits77 (price apportions : Bool) := !price && apportions

theorem textualCase (a : Bool) :
    ((words.drop 1).take 8 = ["לא", "יאמר", "אדם", "לטבח", "שקול", "לי", "בדינר", "בשר"] ∧
     (words.drop 9).take 4 = ["אבל", "שוחט", "ומחלק", "ביניהם:"]) ∧
    (fits77 true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    ((words.drop 5).take 4 = ["שקול", "לי", "בדינר", "בשר"] ∧
     (words.drop 9).take 4 = ["אבל", "שוחט", "ומחלק", "ביניהם:"]) ∧
    (fits77 p true = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AQuotedPriceAndApportionmentOnTheFestival
