import VerifiedTalmud.Catalog
/-! 72b:9–11. The first flag marks a bill whose validity is in doubt, as in the latter clause for the Rabbis and, by Rav Huna, in the first clause for Rabbi Yose; the second marks Rabbi Yehuda HaNasi’s view that the bill is fully valid. She performs ḥalitza unless the bill is held fully valid. The first flag marks Rabbi following Rabbi Yose, the second Rabbi Yose following Rabbi; Rav Huna teaches that neither holds, so they do not hold alike. -/
namespace Talmud.DivorceAfterDeathAndHalitza
open Catalog

def paragraph9 : List String := ["ואיכא", "דמתני", "לה", "אסיפא", "זה", "גיטך", "לאחר", "מיתה", "לא", "אמר", "כלום", "אמר", "רב", "הונא", "ולדברי", "ר'", "יוסי", "חולצת"]
def paragraph10 : List String := ["פשיטא", "מדסיפא", "לרבנן", "חולצת", "רישא", "נמי", "לר'", "יוסי", "חולצת"]
def paragraph11 : List String := ["מהו", "דתימא", "רבי", "יוסי", "בהא", "כרבי", "ס\"ל", "דאמר", "גיטא", "מעליא", "הוי", "וחליצה", "נמי", "לא", "תיבעי", "קמ\"ל", "דלא", "רבי", "סבר", "לה", "כר'", "יוסי", "ולא", "ר'", "יוסי", "סבר", "לה", "כרבי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev halitzaRequired (validityInDoubt rabbiView : Bool) := validityInDoubt && !rabbiView
abbrev holdsAlike (rabbiFollowsYose yoseFollowsRabbi : Bool) := rabbiFollowsYose || yoseFollowsRabbi

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 11).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 29).take 3 = ["רבי", "יוסי", "בהא"]) else
  if p = «rabi» then decide ((words.drop 43).take 3 = ["דלא", "רבי", "סבר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 18).take 4 = ["פשיטא", "מדסיפא", "לרבנן", "חולצת"]) ∧
    (halitzaRequired true false = true ∧ halitzaRequired true true = false ∧ halitzaRequired false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (y r : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 35).take 7 = ["גיטא", "מעליא", "הוי", "וחליצה", "נמי", "לא", "תיבעי"]) ∧
    (holdsAlike false false = false ∧ holdsAlike true y = true ∧ holdsAlike r true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases r <;> decide

end Talmud.DivorceAfterDeathAndHalitza
