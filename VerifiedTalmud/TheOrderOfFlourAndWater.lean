import VerifiedTalmud.Catalog
/-! 37b:2. The first preparation puts flour onto the boiling liquid. True in the first input denotes Beit Hillel. In the second preparation the liquid goes on the flour. The two schools exchange the obligation and exemption. -/
namespace Talmud.TheOrderOfFlourAndWater
open Catalog

def words : List String := ["מיתיבי", "המעיסה", "בית", "שמאי", "פוטרין", "וב\"ה", "מחייבין", "החליטה", "בית", "שמאי", "מחייבין", "ובית", "הלל", "פוטרין", "איזהו", "המעיסה", "ואיזהו", "החליטה", "המעיסה", "קמח", "שעל", "גבי", "מוגלשין", "החליטה", "מוגלשין", "שעל", "גבי", "קמח"]

abbrev liable (hillel flourOnTop : Bool) := hillel == flourOnTop

theorem textualCase (h : Bool) :
    ((words.drop 1).take 6 = ["המעיסה", "בית", "שמאי", "פוטרין", "וב\"ה", "מחייבין"] ∧
     (words.drop 18).take 5 = ["המעיסה", "קמח", "שעל", "גבי", "מוגלשין"]) ∧
    (liable h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 7).take 7 = ["החליטה", "בית", "שמאי", "מחייבין", "ובית", "הלל", "פוטרין"] ∧
     (words.drop 23).take 5 = ["החליטה", "מוגלשין", "שעל", "גבי", "קמח"]) ∧
    (liable h false = !h ∧ liable h false = liable (!h) true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheOrderOfFlourAndWater
