import VerifiedTalmud.Catalog
/-! 52b:7–16. Assume no direct vessel-to-vessel or vessel-to-person transfer. The prescribed table avoids the cushion route to the hands. Their ban on a second-degree table also blocks the wet route to food. They allow a second-degree table and prioritize food over hands in the alternative explanation. With both surfaces impure, a wet cloth switches which target is at risk. A dry cloth carries neither route. -/
namespace Talmud.DampClothTransmissionRoutes
open Catalog

def paragraph7 : List String := ["ב\"ש", "אומרים", "מקנח", "וכו':"]
def paragraph8 : List String := ["ת\"ר", "בית", "שמאי", "אומרים", "מקנח", "ידיו", "במפה", "ומניחה", "על", "השלחן", "שאם", "אתה", "אומר", "על", "הכסת", "גזרה", "שמא", "יטמאו", "משקין", "שבמפה", "מחמת", "הכסת", "ויחזרו", "ויטמאו", "את", "הידים"]
def paragraph9 : List String := ["ונטמייה", "כסת", "למפה", "אין", "כלי", "מטמא", "כלי"]
def paragraph10 : List String := ["ונטמייה", "כסת", "לגברא", "גופיה", "אין", "כלי", "מטמא", "אדם"]
def paragraph11 : List String := ["ובה\"א", "על", "הכסת", "שאם", "אתה", "אומר", "על", "השלחן", "גזרה", "שמא", "יטמאו", "משקים", "שבמפה", "מחמת", "השלחן", "ויחזרו", "ויטמאו", "את", "האוכלין"]
def paragraph12 : List String := ["ולטמא", "שלחן", "לאוכלין", "שבתוכו", "הכא", "בשלחן", "שני", "עסקינן", "ואין", "שני", "עושה", "שלישי", "בחולין", "אלא", "ע\"י", "משקין"]
def paragraph13 : List String := ["במאי", "קמיפלגי", "ב\"ש", "סברי", "אסור", "להשתמש", "בשלחן", "שני", "גזרה", "משום", "אוכלי", "תרומה"]
def paragraph14 : List String := ["וב\"ה", "סברי", "מותר", "להשתמש", "בשלחן", "שני", "אוכלי", "תרומה", "זריזין", "הם"]
def paragraph15 : List String := ["ד\"א", "אין", "נט\"י", "לחולין", "מן", "התורה"]
def paragraph16 : List String := ["מאי", "ד\"א", "הכי", "קאמרי", "להו", "ב\"ה", "לב\"ש", "וכי", "תימרו", "מ\"ש", "גבי", "אוכלין", "דחיישינן", "ומ\"ש", "גבי", "ידים", "דלא", "חיישינן", "אפילו", "הכי", "הא", "עדיפא", "דאין", "נט\"י", "לחולין", "מן", "התורה", "מוטב", "שיטמאו", "ידים", "דלית", "להו", "עיקר", "מדאורייתא", "ואל", "יטמאו", "אוכלים", "דאית", "להו", "עיקר", "מדאורייתא:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def handRisk (onTable wet cushionImpure : Bool) :=
  !onTable && wet && cushionImpure
def foodRisk (onTable wet tableImpure : Bool) :=
  onTable && wet && tableImpure
def permitsTable (hillel tableImpure : Bool) := hillel || !tableImpure

theorem textualCase (wet c t : Bool) :
    ((words.drop 0).take 3 = ["ב\"ש", "אומרים", "מקנח"] ∧
     (words.drop 11).take 3 = ["ומניחה", "על", "השלחן"] ∧
     (words.drop 33).take 4 = ["אין", "כלי", "מטמא", "כלי"] ∧
     (words.drop 41).take 4 = ["אין", "כלי", "מטמא", "אדם"] ∧
     (words.drop 84).take 4 = ["אסור", "להשתמש", "בשלחן", "שני"]) ∧
    (handRisk true wet c = false ∧ (permitsTable false t = true → foodRisk true wet t = false) ∧ (handRisk false wet c = true ↔ wet = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases wet <;> cases c <;> cases t <;> decide

theorem consequence (wet : Bool) :
    ((words.drop 45).take 3 = ["ובה\"א", "על", "הכסת"] ∧
     (words.drop 72).take 8 = ["ואין", "שני", "עושה", "שלישי", "בחולין", "אלא", "ע\"י", "משקין"] ∧
     (words.drop 94).take 4 = ["מותר", "להשתמש", "בשלחן", "שני"] ∧
     (words.drop 102).take 6 = ["ד\"א", "אין", "נט\"י", "לחולין", "מן", "התורה"] ∧
     (words.drop 135).take 3 = ["מוטב", "שיטמאו", "ידים"]) ∧
    (permitsTable true true = true ∧ foodRisk false wet true = false ∧ handRisk false wet true = wet ∧ foodRisk true wet true = wet) := by
  refine ⟨by decide, ?_⟩
  cases wet <;> decide

end Talmud.DampClothTransmissionRoutes
