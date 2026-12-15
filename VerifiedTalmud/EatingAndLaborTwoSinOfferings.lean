import VerifiedTalmud.Catalog
/-! 81a:7. First flag: he ate and drank in one lapse; second: he ate and also did labor. Eating and drinking are one category (one offering); eating and labor are two. First flag: the food is fit to eat; second: it is Yom Kippur. Food unfit for eating, or brine and fish oil, does not count as eating. -/
namespace Talmud.EatingAndLaborTwoSinOfferings
open Catalog

def words : List String := ["מתני׳", "אכל", "ושתה", "בהעלם", "אחד", "אינו", "חייב", "אלא", "חטאת", "אחת", "אכל", "ועשה", "מלאכה", "חייב", "(שני)", "חטאות", "אכל", "אוכלין", "שאינן", "ראוין", "לאכילה", "ושתה", "משקין", "שאינן", "ראוין", "לשתיה", "ושתה", "ציר", "או", "מורייס", "פטור"]

abbrev offerings (ateDrank ateAndLabored : Bool) : Nat := if ateAndLabored then 2 else if ateDrank then 1 else 0
abbrev liableFood (fitToEat yomKippur : Bool) : Bool := fitToEat && yomKippur

theorem textualCase (d : Bool) :
    ((words.drop 5).take 5 = ["אינו", "חייב", "אלא", "חטאת", "אחת"]) ∧
    (offerings true false = 1 ∧ offerings d true = 2) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (y : Bool) :
    ((words.drop 16).take 5 = ["אכל", "אוכלין", "שאינן", "ראוין", "לאכילה"]) ∧
    (liableFood false y = false ∧ liableFood true true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.EatingAndLaborTwoSinOfferings
