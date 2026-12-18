import VerifiedTalmud.Catalog
/-! 120a:11–13. The flags say whether the measure is for Yom Kippur and whether the fat congealed. Only congealed fat joins the meat. -/
namespace Talmud.CongealedFatJoins
open Catalog

def paragraph11 : List String := ["מאי", "איריא", "קריש", "כי", "לא", "קריש", "נמי", "דאמר", "ריש", "לקיש", "ציר", "שעל", "גבי", "ירק", "מצטרף", "לככותבת", "ביום", "הכפורים"]
def paragraph12 : List String := ["התם", "משום", "יתובי", "דעתא", "הוא", "בכל", "דהו", "מיתבא", "דעתיה"]
def paragraph13 : List String := ["הכא", "משום", "איצטרופי", "הוא", "אי", "קריש", "מצטרף", "אי", "לא", "קריש", "לא", "מצטרף:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev joins2398 (yomKippur congealed : Bool) : Bool := yomKippur || congealed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 3 = ["דאמר", "ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 11 = ["דאמר", "ריש", "לקיש", "ציר", "שעל", "גבי", "ירק", "מצטרף", "לככותבת", "ביום", "הכפורים"]) ∧
    (joins2398 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 31).take 8 = ["אי", "קריש", "מצטרף", "אי", "לא", "קריש", "לא", "מצטרף:"]) ∧
    (joins2398 false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CongealedFatJoins
