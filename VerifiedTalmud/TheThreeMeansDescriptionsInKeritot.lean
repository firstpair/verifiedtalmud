import VerifiedTalmud.Catalog
/-! 10b:5–6. Encode wealth by zero, poverty by one and extreme poverty by two. Record only the labels expressly assigned in this enumeration. Compare mention of wealth and extreme poverty in order for childbirth, the person recovering from tzaraat and the final cluster of offenses. -/
namespace Talmud.TheThreeMeansDescriptionsInKeritot
open Catalog

def paragraph5 : List String := ["גמ׳", "תנו", "רבנן", "יש", "מביא", "בדלות", "ועשירות", "ויש", "מביא", "בדלות", "ויש", "מביא", "בדלי", "דלות"]
def paragraph6 : List String := ["יולדת", "מביאה", "בדלות", "ועשירות", "מצורע", "מביא", "בדלות", "שמיעת", "הקול", "ובטוי", "שפתים", "וטומאת", "מקדש", "וקדשיו", "מביאין", "בדלות", "ודלי", "דלות"]

def words : List String := paragraph5 ++ paragraph6
abbrev categories113 := [[0,1],[1],[1,2]]

theorem textualCase  :
    ((words.drop 14).take 4 = ["יולדת", "מביאה", "בדלות", "ועשירות"] ∧
     (words.drop 18).take 3 = ["מצורע", "מביא", "בדלות"] ∧
     (words.drop 28).take 4 = ["מביאין", "בדלות", "ודלי", "דלות"]) ∧
    (categories113.all (fun xs => xs.contains 1) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["בדלות", "ועשירות"] ∧
     (words.drop 18).take 3 = ["מצורע", "מביא", "בדלות"] ∧
     (words.drop 29).take 3 = ["בדלות", "ודלי", "דלות"]) ∧
    (categories113.map (fun xs => (xs.contains 0, xs.contains 2)) = [(true,false),(false,false),(false,true)]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreeMeansDescriptionsInKeritot
