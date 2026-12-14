import VerifiedTalmud.Catalog
/-! 13b:16–18. The first two flags mark an intention of piggul about the right or left thigh, the third Rabbi Yose’s view. Piggul of the right thigh does not reach the left one. On the Sages’ view there is no extirpation until he intends an olive’s size in both. That ruling would make the two thighs one body. -/
namespace Talmud.PiggulOfOneThighOnly
open Catalog

def paragraph16 : List String := ["גמ׳", "אמר", "רב", "הונא", "אומר", "היה", "רבי", "יוסי", "פיגל", "בירך", "של", "ימין", "לא", "נתפגל", "הירך", "של", "שמאל", "מאי", "טעמא", "איבעית", "אימא", "סברא", "ואיבעית", "אימא", "קרא"]
def paragraph17 : List String := ["איבעית", "אימא", "סברא", "לא", "עדיפא", "מחשבה", "ממעשה", "הטומאה", "אילו", "איטמי", "חד", "אבר", "מי", "איטמי", "ליה", "כוליה", "ואיבעית", "אימא", "קרא", "(ויקרא", "ז,", "יח)", "והנפש", "האוכלת", "ממנו", "עונה", "תשא", "ממנו", "ולא", "מחבירו"]
def paragraph18 : List String := ["איתיביה", "רב", "נחמן", "לרב", "הונא", "(וחכמים", "אומרים)", "לעולם", "אין", "בו", "כרת", "עד", "שיפגל", "בשתיהן", "בכזית", "בשתיהן", "אין", "באחת", "מהן", "לא"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev karet (rightThigh leftThigh yoseView : Bool) : Bool := if yoseView then rightThigh else rightThigh && leftThigh

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 4 = ["אומר", "היה", "רבי", "יוסי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 55).take 3 = ["איתיביה", "רב", "נחמן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 9 = ["פיגל", "בירך", "של", "ימין", "לא", "נתפגל", "הירך", "של", "שמאל"]) ∧
    (karet false l true = false ∧ karet true l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 66).take 5 = ["עד", "שיפגל", "בשתיהן", "בכזית", "בשתיהן"]) ∧
    (karet true false false = false ∧ karet true true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.PiggulOfOneThighOnly
