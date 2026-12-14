import VerifiedTalmud.Catalog
/-! 24a:13–14. Collection with the left hand is valid because “right hand” is not stated for collection. Rabbi Shimon appears only as an abbreviation and is not named here. If so, placing the blood, where also only “finger” is said and not “right hand”, would be valid with the left; the model shows that consequence. -/
namespace Talmud.RightHandNotStatedForCollection
open Catalog

def paragraph13 : List String := ["אמר", "רב", "יהודה", "לעולם", "לית", "ליה", "גזירה", "שוה", "והכי", "קאמר", "וכי", "נאמר", "יד", "ימין", "בקבלה", "הואיל", "ולא", "נאמר", "יד", "ימין", "בקבלה", "קבל", "בשמאל", "כשר"]
def paragraph14 : List String := ["א\"ל", "רבה", "א\"ה", "אפילו", "נתינה", "נמי", "ועוד", "וכי", "לית", "ליה", "לר\"ש", "ג\"ש", "והתניא", "ר\"ש", "אומר", "כל", "מקום", "שנאמר", "יד", "אינה", "אלא", "ימין", "אצבע", "אינה", "אלא", "ימין"]

def words : List String := paragraph13 ++ paragraph14
abbrev leftValidByRavYehuda (rightHandStated isPlacing : Bool) := !rightHandStated

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 25).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 15).take 8 = ["הואיל", "ולא", "נאמר", "יד", "ימין", "בקבלה", "קבל", "בשמאל"]) ∧
    (leftValidByRavYehuda false false = true ∧ leftValidByRavYehuda true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 27).take 4 = ["אפילו", "נתינה", "נמי", "ועוד"]) ∧
    (leftValidByRavYehuda false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RightHandNotStatedForCollection
