import VerifiedTalmud.Catalog
/-! 127a:5–7. The suggested defense of Rav Sheizevi adds a non-birth possibility to the two birth classifications. Count categories only. The wording is the proposed expanded formulation. The concluding difficulty remains. -/
namespace Talmud.StringencyAndTheMissingThirdCategory
open Catalog

def paragraph5 : List String := ["לימא", "תיהוי", "תיובתא", "דרב", "שיזבי"]
def paragraph6 : List String := ["תנא", "ספוקי", "מספקא", "ליה", "ולחומרא"]
def paragraph7 : List String := ["אי", "הכי", "תשב", "לזכר", "ולנקבה", "ולנדה", "מיבעי", "ליה", "קשיא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mentioned := (paragraph7.drop 3).take 3
abbrev possible (birthUncertain : Bool) : Nat := 2 + if birthUncertain then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((words.drop 3).take 2 = ["דרב", "שיזבי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     (words.drop 0).take 5 = ["לימא", "תיהוי", "תיובתא", "דרב", "שיזבי"] ∧
     (words.drop 5).take 5 = ["תנא", "ספוקי", "מספקא", "ליה", "ולחומרא"]) ∧
    (possible b = 3 ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-sheizvi» = true ∧
     (words.drop 12).take 7 = ["תשב", "לזכר", "ולנקבה", "ולנדה", "מיבעי", "ליה", "קשיא"]) ∧
    (mentioned = ["לזכר","ולנקבה","ולנדה"] ∧ paragraph7.getLast? = some "קשיא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StringencyAndTheMissingThirdCategory
