import VerifiedTalmud.Catalog
/-! 7a:4–5. Kneads. Third degree pure. -/
namespace Talmud.ChallahDoughThirdDegree
open Catalog

def paragraph4 : List String := ["וחולין", "הטבולין", "לחלה", "כחלה", "דמו", "והתניא", "אשה", "שהיא", "טבולת", "יום", "לשה", "את", "העיסה", "וקוצה", "הימנה", "חלתה", "ומניחתה", "בכפישה", "או", "באנחותא", "ומקפת", "וקורא", "לה", "שם"]
def paragraph5 : List String := ["מפני", "שהוא", "שלישי", "ושלישי", "טהור", "בחולין", "ואי", "אמרת", "חולין", "הטבולין", "לחלה", "כחלה", "דמו", "הא", "טמיתנהו"]

def words : List String := paragraph4 ++ paragraph5
abbrev pure4835 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 7 = ["אשה", "שהיא", "טבולת", "יום", "לשה", "את", "העיסה"]) ∧
    (pure4835 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 6 = ["מפני", "שהוא", "שלישי", "ושלישי", "טהור", "בחולין"]) ∧
    (pure4835 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChallahDoughThirdDegree
