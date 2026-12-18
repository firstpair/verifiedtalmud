import VerifiedTalmud.Catalog
/-! 9a:11–13. It excludes a stolen sukka. The flag says whether another verse is written for that purpose. Another verse excludes stolen fringes, leaving “for you” free. -/
namespace Talmud.ForYouAndForThem
open Catalog

def paragraph11 : List String := ["שאני", "התם", "דאמר", "קרא", "(דברים", "כב,", "יב)", "גדילים", "תעשה", "לך", "לך", "לשם", "חובך", "הכא", "נמי", "חג", "הסוכות", "תעשה", "לך", "לך", "לשם", "חובך"]
def paragraph12 : List String := ["ההוא", "מיבעי", "ליה", "למעוטי", "גזולה", "התם", "נמי", "מיבעי", "ליה", "למעוטי", "גזולה"]
def paragraph13 : List String := ["התם", "כתיב", "קרא", "אחרינא", "(במדבר", "טו,", "לח)", "ועשו", "להם", "משלהם:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev excludesStolen2288 (secondVerse : Bool) := secondVerse

theorem textualCase  :
    ((words.drop 22).take 5 = ["ההוא", "מיבעי", "ליה", "למעוטי", "גזולה"]) ∧
    (excludesStolen2288 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 4 = ["התם", "כתיב", "קרא", "אחרינא"]) ∧
    (excludesStolen2288 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForYouAndForThem
