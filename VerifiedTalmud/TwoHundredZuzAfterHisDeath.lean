import VerifiedTalmud.Catalog
/-! 60b:3–5. First flag: she paid; second: the bill was lost. Once she pays she is divorced even though the bill was torn or lost. Flags: she paid; the payment went to a relative after his death; Rabban Shimon ben Gamliel’s view. If she paid him she is free of the levirate; Rabban Shimon ben Gamliel lets her pay his brother, father or a relative. רשב"ג in this baraita is read as the Tanna Rabban Shimon ben Gamliel II. -/
namespace Talmud.TwoHundredZuzAfterHisDeath
open Catalog

def paragraph3 : List String := ["ואי", "איתמר", "בהך", "בהך", "קאמר", "רב", "הונא", "משום", "דאיהו", "לא", "כסיף", "ליה", "למתבעה", "אבל", "הכא", "דאיהי", "כסיפא", "לה", "למיתבעיה", "אימא", "מודי", "ליה", "לרב", "יהודה", "צריכא"]
def paragraph4 : List String := ["מיתיבי", "הרי", "זה", "גיטך", "ע\"מ", "שתתני", "לי", "מאתים", "זוז", "אע\"פ", "שנתקרע", "הגט", "או", "שאבד", "הרי", "זו", "מגורשת", "לאחר", "לא", "תנשא", "עד", "שתתן"]
def paragraph5 : List String := ["ועוד", "תניא", "אמר", "לה", "הרי", "זה", "גיטך", "ע\"מ", "שתתני", "לי", "מאתים", "זוז", "ומת", "נתנה", "אין", "זקוקה", "ליבם", "לא", "נתנה", "זקוקה", "ליבם", "רשב\"ג", "אומר", "נותנת", "לאחיו", "או", "לאביו", "או", "לאחד", "מן", "הקרובים"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev divorced (paid getLost : Bool) : Bool := paid
abbrev freed (paid toRelative rashbagView : Bool) : Bool := paid && (!toRelative || rashbagView)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 2 = ["רב", "הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 22).take 2 = ["לרב", "יהודה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 68).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 34).take 8 = ["אע\"פ", "שנתקרע", "הגט", "או", "שאבד", "הרי", "זו", "מגורשת"]) ∧
    (divorced true l = true ∧ divorced false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (r v : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 70).take 8 = ["נותנת", "לאחיו", "או", "לאביו", "או", "לאחד", "מן", "הקרובים"]) ∧
    (freed true false v = true ∧ freed true true true = true ∧ freed true true false = false ∧ freed false r v = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases v <;> decide

end Talmud.TwoHundredZuzAfterHisDeath
