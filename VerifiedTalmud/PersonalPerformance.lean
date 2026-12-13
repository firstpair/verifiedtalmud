import VerifiedTalmud.Catalog
/-! 41a:4,6. The alternative placements of Rav Yosef’s comment, using the original wording of both examples. -/
namespace Talmud.PersonalPerformance
open Catalog

def first : List String := ["מצוה", "בו", "יותר", "מבשלוחו", "כי", "הא", "דרב", "ספרא", "מחריך", "רישא", "רבא", "מלח", "שיבוטא"]
def second : List String := ["מצוה", "בה", "יותר", "מבשלוחה", "כי", "הא", "דרב", "ספרא", "מחריך", "רישא", "רבא", "מלח", "שיבוטא"]

def exampleText (p : Person) := if p = «rav-safra» then (first.drop 6).take 4 else first.drop 10

theorem shared : first.drop 4 = second.drop 4 ∧ first.take 4 ≠ second.take 4 := by decide

theorem twoExamples : exampleText «rav-safra» ++ exampleText «rava» = second.drop 6 := by decide

theorem distinguish : exampleText «rav-safra» ≠ exampleText «rava» ∧ (exampleText «rav-safra»).length = (exampleText «rava»).length + 1 := by decide

end Talmud.PersonalPerformance
