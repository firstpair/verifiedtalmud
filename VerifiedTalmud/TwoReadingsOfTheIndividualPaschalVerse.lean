import VerifiedTalmud.Catalog
/-! 91b:8–10. Order Shimon’s question, Yitzḥak’s acquisition distinction and Yosei’s individual-offering reading. Compare the shortened wording with the actual wording containing the term for man. -/
namespace Talmud.TwoReadingsOfTheIndividualPaschalVerse
open Catalog

def paragraph8 : List String := ["ומאי", "איש", "דקאמר", "ר\"ש", "אי", "נימא", "(שמות", "יב,", "ג)", "ויקחו", "להם", "איש", "שה", "לבית", "אבות", "וגו'", "ההוא", "מיבעי", "ליה", "לכדרבי", "יצחק", "דאמר", "איש", "זוכה", "ואין", "קטן", "זוכה"]
def paragraph9 : List String := ["ואלא", "(שמות", "יב,", "ד)", "מאיש", "לפי", "אכלו", "הא", "מדר'", "יוסי", "סבר", "לה", "כר'", "שמעון", "רבי", "שמעון", "נמי", "סבר", "לה", "כר'", "יוסי", "וההוא", "מיבעי", "ליה", "דשוחטין", "את", "הפסח", "על", "היחיד"]
def paragraph10 : List String := ["אמר", "לך", "אם", "כן", "נכתוב", "רחמנא", "לפי", "אכלו", "מאי", "איש", "שמעת", "מינה", "תרתי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev speakers := [«shimon-bar-yochai»,«rabbi-yitzhak»,«rabbi-yose-b-chalafta»]
abbrev lessons (extra : Bool) := if extra then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["ר\"ש"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 20).take 1 = ["יצחק"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 36).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["ומאי", "איש", "דקאמר", "ר\"ש"] ∧
     (words.drop 19).take 8 = ["לכדרבי", "יצחק", "דאמר", "איש", "זוכה", "ואין", "קטן", "זוכה"] ∧
     (words.drop 51).take 5 = ["דשוחטין", "את", "הפסח", "על", "היחיד"]) ∧
    (speakers.drop 1 = [«rabbi-yitzhak»,«rabbi-yose-b-chalafta»] ∧ speakers.head? = some «shimon-bar-yochai» ∧ «rabbi-yitzhak» ≠ «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 58).take 11 = ["אם", "כן", "נכתוב", "רחמנא", "לפי", "אכלו", "מאי", "איש", "שמעת", "מינה", "תרתי"]) ∧
    (lessons e = 2 ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TwoReadingsOfTheIndividualPaschalVerse
