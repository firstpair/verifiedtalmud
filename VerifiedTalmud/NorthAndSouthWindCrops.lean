import VerifiedTalmud.Catalog
/-! 147a:13–15. The first flag marks the north wind rather than the south, the second wheat at a third of its growth rather than olives in blossom. Each wind helps one crop and harms the other. Three attributions are recorded. The Table, with bread, stands in the north and the Candelabrum, with oil, in the south. -/
namespace Talmud.NorthAndSouthWindCrops
open Catalog

def paragraph13 : List String := ["ורמינהי", "מזרחית", "לעולם", "יפה", "מערבית", "לעולם", "קשה", "רוח", "צפונית", "יפה", "לחטים", "בשעה", "שהביאו", "שליש", "וקשה", "לזיתים", "בשעה", "שיניצו", "ורוח", "דרומית", "קשה", "לחטין", "בשעה", "שהביאו", "שליש", "ויפה", "לזיתים", "בשעה", "שיניצו"]
def paragraph14 : List String := ["ואמר", "רב", "יוסף", "ואיתימא", "מר", "זוטרא", "ואיתימא", "רב", "נחמן", "בר", "יצחק", "וסימנך", "שלחן", "בצפון", "ומנורה", "בדרום", "האי", "מרבי", "דידיה", "והאי", "מרבי", "דידיה"]
def paragraph15 : List String := ["לא", "קשיא", "הא", "לן", "והא", "להו"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev good (north wheat : Bool) := north == wheat
abbrev sayer (version : Nat) : Person := if version = 0 then «rav-yosef-b-chiyya» else if version = 1 then «mar-zutra» else «rav-nahman-b-yitzhak»

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 29).take 3 = ["ואמר", "רב", "יוסף"]) else
  if p = «mar-zutra» then decide ((words.drop 33).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 36).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (n w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 7).take 4 = ["רוח", "צפונית", "יפה", "לחטים"] ∧
     (words.drop 18).take 4 = ["ורוח", "דרומית", "קשה", "לחטין"]) ∧
    (good n w = !good (!n) w ∧ good true true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 40).take 5 = ["וסימנך", "שלחן", "בצפון", "ומנורה", "בדרום"]) ∧
    (sayer 0 = «rav-yosef-b-chiyya» ∧ sayer 1 = «mar-zutra» ∧ sayer 2 = «rav-nahman-b-yitzhak») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NorthAndSouthWindCrops
