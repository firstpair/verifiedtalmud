import VerifiedTalmud.Catalog
/-! 63a:20. Take east as the ordinary ascent side and west as the descent side in the later clarification. Model the three exceptions as using the west for both movements. The exception continues on the next page. Restrict the bird case to the stated overflow from the east. Enumerate the wine and water libations and the bird burnt offering. -/
namespace Talmud.AscentAtTheSouthwestCorner
open Catalog

def words : List String := ["כל", "העולין", "למזבח", "עולין", "דרך", "ימין"]
def context63ap18 : List String := ["מתני׳", "חטאת", "העוף", "היתה", "נעשית", "על", "קרן", "דרומית", "מערבית", "ובכל", "מקום", "היתה", "כשירה", "אלא", "זה", "היתה", "מקומה", "ושלשה", "דברים", "היתה", "אותה", "קרן", "משמשת", "מלמטה", "ושלשה", "מלמעלה", "מלמטה", "חטאת", "העוף", "והגשות", "ושירי", "הדם"]
def context63ap19 : List String := ["ומלמעלן", "ניסוך", "היין", "והמים", "ועולת", "העוף", "כשהיא", "רבה", "במזרח"]
def context63bp1 : List String := ["ומקיפין", "ויורדין", "דרך", "שמאל", "חוץ", "מן", "העולה", "לג'", "אלו", "שהיו", "עולין", "ויורדין", "על", "העקב:"]
def context64bp2 : List String := ["ת\"ר", "כל", "העולין", "למזבח", "עולין", "דרך", "ימין", "ויורדין", "דרך", "שמאל", "עולין", "דרך", "מזרח", "ויורדין", "דרך", "מערב", "חוץ", "מן", "העולה", "לשלשה", "דברים", "הללו", "שעולים", "דרך", "מערב", "ויורדין", "דרך", "מערב", "עולין", "דרך", "ימין", "ויורדין", "דרך", "ימין"]


inductive Route where
  | ordinary | wine | water | bird
  deriving DecidableEq
def eastUp (r : Route) := decide (r = .ordinary)
def westDown (_r : Route) := true

theorem generalRule (r : Route) :
    ((context64bp2.drop 10).take 6 = ["עולין", "דרך", "מזרח", "ויורדין", "דרך", "מערב"] ∧
     (words.drop 0).take 6 = ["כל", "העולין", "למזבח", "עולין", "דרך", "ימין"]) ∧
    ((eastUp r = true ∧ westDown r = true) ↔ r = .ordinary) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem threeUpperUses (r : Route) :
    ((context63ap18.drop 24).take 2 = ["ושלשה", "מלמעלה"] ∧
     (context63ap19.drop 1).take 5 = ["ניסוך", "היין", "והמים", "ועולת", "העוף"] ∧
     (context63bp1.drop 4).take 5 = ["חוץ", "מן", "העולה", "לג'", "אלו"] ∧
     (words.drop 3).take 3 = ["עולין", "דרך", "ימין"]) ∧
    (eastUp r = false ↔ r ∈ [Route.wine, .water, .bird]) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AscentAtTheSouthwestCorner
