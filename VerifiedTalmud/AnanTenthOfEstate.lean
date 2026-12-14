import VerifiedTalmud.Catalog
/-! 69a:15–17. Let the estate be ten equal parts t. Rav Huna’s question asks whether the tenth is taken from land or movables. Let l and m be the amounts from each. -/
namespace Talmud.AnanTenthOfEstate
open Catalog

def paragraph15 : List String := ["שלח", "ליה", "רב", "ענן", "לרב", "הונא", "הונא", "חברין", "שלם", "כי", "אתיא", "הא", "איתתא", "לקמך", "אגבה", "עישור", "נכסי", "הוה", "יתיב", "רב", "ששת", "קמיה", "אמר", "ליה", "זיל", "אימא", "ליה", "ובשמתא", "יהא", "מאן", "דלא", "אמר", "ליה", "ענן", "ענן", "ממקרקעי", "או", "ממטלטלי", "ומאן", "יתיב", "בי", "מרזיחא", "ברישא"]
def paragraph16 : List String := ["אזל", "רב", "ששת", "לקמיה", "דרב", "ענן", "אמר", "ליה", "מר", "רבה", "ורב", "הונא", "רביה", "דרבה", "ושמותי", "שמית", "מאן", "דלא", "אמר", "ליה", "ואי", "לאו", "דשמית", "לא", "הוה", "קאמינא", "ענן", "ענן", "ממקרקעי", "או", "ממטלטלי", "ומאן", "יתיב", "בי", "מרזיחא", "ברישא"]
def paragraph17 : List String := ["אזל", "רב", "ענן", "לקמיה", "דמר", "עוקבא", "א\"ל", "חזי", "מר", "היכי", "שלח", "לי", "רב", "הונא", "ענן", "ענן", "ועוד", "מרזיחא", "דשלח", "לי", "[לא", "ידענא]", "מאי", "ניהו", "א\"ל", "אימא", "לי", "איזי"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17


def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 3).take 1 = ["ענן"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 1 = ["הונא"]) else
  if p = «rav-sheshet» then decide ((words.drop 20).take 1 = ["ששת"]) else
  if p = «mar-ukva» then decide ((words.drop 84).take 1 = ["עוקבא"]) else
  false

theorem textualCase (e t : Nat) :
    (inPassage «rav-anan» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 14).take 3 = ["אגבה", "עישור", "נכסי"]) ∧
    (e = 10*t → e - t = 9*t) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l m t : Nat) :
    (inPassage «rav-anan» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 43).take 6 = ["אזל", "רב", "ששת", "לקמיה", "דרב", "ענן"] ∧
     (words.drop 79).take 6 = ["אזל", "רב", "ענן", "לקמיה", "דמר", "עוקבא"]) ∧
    (l + m = t → l = 0 → m = t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AnanTenthOfEstate
