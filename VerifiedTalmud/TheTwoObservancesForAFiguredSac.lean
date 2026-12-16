import VerifiedTalmud.Catalog
/-! 3:3:1. Limit the cases to the four descriptions in this mishna. The pair records male and female birth observances in their textual order. Model a ritual classification only. The clause applies both restrictions together. -/
namespace Talmud.TheTwoObservancesForAFiguredSac
open Catalog

def words : List String := ["משנה:", "הַמַּפֶּלֶת", "שְׁפִיר", "מָלֵא", "מַיִם", "מָלֵא", "דָם", "מָלֵא", "גְנִינִים", "אֵינָהּ", "חוֹשֶׁשֶׁת", "לַוְולָד.", "וְאִם", "הָיָה", "מְרוּקָם", "תֵּשֵׁב", "לַזָּכָר", "וְלַנְּקֵיבָה."]

inductive Finding1139 where
  | water | blood | flakes | formed
  deriving DecidableEq
open Finding1139
def observe1139 : Finding1139 → Bool × Bool
  | formed => (true,true)
  | _ => (false,false)

theorem textualCase (f : Finding1139) :
    ((words.drop 1).take 11 = ["הַמַּפֶּלֶת", "שְׁפִיר", "מָלֵא", "מַיִם", "מָלֵא", "דָם", "מָלֵא", "גְנִינִים", "אֵינָהּ", "חוֹשֶׁשֶׁת", "לַוְולָד."]) ∧
    (observe1139 f = (false,false) ↔ f ∈ [water,blood,flakes]) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Finding1139) :
    ((words.drop 12).take 6 = ["וְאִם", "הָיָה", "מְרוּקָם", "תֵּשֵׁב", "לַזָּכָר", "וְלַנְּקֵיבָה."]) ∧
    ((observe1139 f).1 = (observe1139 f).2 ∧ ((observe1139 f).1 = true ↔ f = formed)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheTwoObservancesForAFiguredSac
