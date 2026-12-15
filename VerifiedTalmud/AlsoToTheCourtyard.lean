import VerifiedTalmud.Catalog
/-! 84a:1–6. Assume no joint eruv. Record permission for each group only if the other lacks comparable access. Use the stated shared access even at ten handbreadths. Compare it with a grant to the courtyard alone. -/
namespace Talmud.AlsoToTheCourtyard
open Catalog

def paragraph1 : List String := ["בני", "עלייה", "ומאי", "קרו", "לה", "מרפסת", "דקסלקי", "במרפסת", "אלמא", "כל", "לזה", "בשלשול", "ולזה", "בזריקה", "נותנין", "אותו", "לזה", "שבשלשול"]
def paragraph2 : List String := ["כדאמר", "רב", "הונא", "לאותן", "הדרים", "במרפסת", "ה\"נ", "לאותן", "הדרין", "במרפסת"]
def paragraph3 : List String := ["אי", "הכי", "אימא", "סיפא", "פחות", "מכאן", "לחצר", "אמאי", "לזה", "בפתח", "ולזה", "בפתח", "הוא"]
def paragraph4 : List String := ["מאי", "לחצר", "אף", "לחצר", "ושניהן", "אסורין"]
def paragraph5 : List String := ["ה\"נ", "מסתברא", "מדקתני", "סיפא", "בד\"א", "בסמוכה", "אבל", "במופלגת", "אפילו", "גבוה", "י'", "טפחים", "לחצר", "מאי", "לחצר", "אילימא", "לחצר", "ושרי", "אמאי", "רשותא", "דתרוייהו", "הוא"]
def paragraph6 : List String := ["אלא", "מאי", "לחצר", "אף", "לחצר", "ושניהן", "אסורין", "ה\"נ", "מאי", "לחצר", "אף", "לחצר", "ושניהן", "אסורין", "ש\"מ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev exclusiveUse (court balcony : Bool) := (court && !balcony, balcony && !court)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 19).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 18).take 6 = ["כדאמר", "רב", "הונא", "לאותן", "הדרים", "במרפסת"] ∧
     (words.drop 36).take 5 = ["לזה", "בפתח", "ולזה", "בפתח", "הוא"] ∧
     (words.drop 41).take 6 = ["מאי", "לחצר", "אף", "לחצר", "ושניהן", "אסורין"]) ∧
    ((exclusiveUse true b).1 = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 53).take 7 = ["אבל", "במופלגת", "אפילו", "גבוה", "י'", "טפחים", "לחצר"] ∧
     (words.drop 65).take 4 = ["אמאי", "רשותא", "דתרוייהו", "הוא"] ∧
     (words.drop 69).take 7 = ["אלא", "מאי", "לחצר", "אף", "לחצר", "ושניהן", "אסורין"]) ∧
    (exclusiveUse true true = (false,false) ∧ exclusiveUse true false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlsoToTheCourtyard
