import VerifiedTalmud.Catalog
/-! 12b:7–9. The flags mark a Levite and a killing inside the city of refuge; the result names the unit he moves between. An Israelite goes from neighbourhood to neighbourhood, a Levite from city to city. A Levite goes from district to district; if he was exiled within his own district, it still protects him, and Rav Aḥa son of Rav Ika cites “in his city of refuge”, the city that has already received him. -/
namespace Talmud.LeviteExiledFromDistrictToDistrict
open Catalog

def paragraph7 : List String := ["מתני׳", "הרג", "באותה", "העיר", "גולה", "משכונה", "לשכונה", "ובן", "לוי", "גולה", "מעיר", "לעיר:"]
def paragraph8 : List String := ["גמ׳", "ת\"ר", "(שמות", "כא,", "יג)", "ושמתי", "לך", "מקום", "וגו'", "ושמתי", "לך", "בחייך", "מקום", "ממקומך", "אשר", "ינוס", "שמה", "מלמד", "שהיו", "ישראל", "מגלין", "במדבר", "להיכן", "מגלין", "למחנה", "לויה"]
def paragraph9 : List String := ["מכאן", "אמרו", "בן", "לוי", "שהרג", "גולה", "מפלך", "לפלך", "ואם", "גלה", "לפלכו", "פלכו", "קולטו", "אמר", "רב", "אחא", "בריה", "דרב", "איקא", "מאי", "קרא", "(במדבר", "לה,", "כח)", "כי", "בעיר", "מקלטו", "ישב", "עיר", "שקלטתו", "כבר:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def exileUnit (levite killedInRefuge : Bool) : String := if killedInRefuge then (if levite then "city" else "neighbourhood") else (if levite then "district" else "city")

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 52).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 4).take 3 = ["גולה", "משכונה", "לשכונה"]) ∧
    (exileUnit false true = "neighbourhood" ∧ exileUnit true true = "city") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 40).take 6 = ["בן", "לוי", "שהרג", "גולה", "מפלך", "לפלך"]) ∧
    (exileUnit true false = "district" ∧ exileUnit false false = "city") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviteExiledFromDistrictToDistrict
