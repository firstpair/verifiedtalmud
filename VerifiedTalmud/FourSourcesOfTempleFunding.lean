import VerifiedTalmud.Catalog
/-! 106b:8–9. Use the funding allocation in the cited objection. Incense shares a source with communal offerings and the vessels share a different source with the golden altar. Check that every entry points to an existing source and that the outer altar and the city wall draw on the two further funds. -/
namespace Talmud.FourSourcesOfTempleFunding
open Catalog

def paragraph8 : List String := ["מיתיבי", "הקטורת", "וכל", "קרבנות", "צבור", "באין", "מתרומת", "הלשכה", "מזבח", "הזהב", "ולבונה", "וכלי", "שרת", "באין", "ממותר", "נסכים"]
def paragraph9 : List String := ["מזבח", "העולה", "הלשכות", "והעזרות", "באין", "מקדשי", "בדק", "הבית", "חוץ", "לחומת", "העזרה", "באין", "משירי", "הלשכות", "זו", "היא", "ששנינו", "חומת", "העיר", "ומגדלותיה", "וכל", "צרכי", "העיר", "באין", "משירי", "הלשכה"]

def words : List String := paragraph8 ++ paragraph9
abbrev treasury1408 := ["collection","libation surplus","maintenance","chamber remainder"]
abbrev expenses1408 := [("incense",0),("communal offerings",0),("gold altar",1),("frankincense",1),("vessels",1),("outer altar",2),("chambers",2),("courtyards",2),("city wall",3),("towers",3),("city needs",3)]
abbrev funding1408 (item : String) := (expenses1408.lookup item).bind (fun i => treasury1408[i]?)

theorem textualCase  :
    ((words.drop 1).take 7 = ["הקטורת", "וכל", "קרבנות", "צבור", "באין", "מתרומת", "הלשכה"] ∧
     (words.drop 8).take 8 = ["מזבח", "הזהב", "ולבונה", "וכלי", "שרת", "באין", "ממותר", "נסכים"]) ∧
    (funding1408 "incense" = funding1408 "communal offerings" ∧ funding1408 "vessels" = funding1408 "gold altar" ∧ funding1408 "incense" ≠ funding1408 "vessels") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 8 = ["מזבח", "העולה", "הלשכות", "והעזרות", "באין", "מקדשי", "בדק", "הבית"] ∧
     (words.drop 33).take 9 = ["חומת", "העיר", "ומגדלותיה", "וכל", "צרכי", "העיר", "באין", "משירי", "הלשכה"]) ∧
    (treasury1408.Nodup ∧ treasury1408.length = 4 ∧ expenses1408.all (fun e => (funding1408 e.1).isSome) = true ∧ funding1408 "outer altar" = some "maintenance" ∧ funding1408 "city wall" = some "chamber remainder") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourSourcesOfTempleFunding
