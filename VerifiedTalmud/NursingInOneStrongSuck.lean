import VerifiedTalmud.Catalog
/-! 13a:15–16. The child sucked in one strong suck, so no drop stayed on the nipple to render the milk susceptible. The flags mark one suck and a drop left behind. Rava gives two: the infant’s mouth is visibly full of milk, and the place of the milk is a spring that needs no preparation. -/
namespace Talmud.NursingInOneStrongSuck
open Catalog

def paragraph15 : List String := ["וכי", "תימא", "לא", "איתכשר", "נתכשר", "בטיפה", "מלוכלכת", "על", "פי", "הדד", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "שינק", "בתקיפה", "אחת", "לא", "הניח", "טיפה", "מלוכלכת", "על", "פי", "הדד"]
def paragraph16 : List String := ["אמר", "רבא", "שתי", "תשובות", "בדבר", "חדא", "דקחזינא", "לפומיה", "דינוקא", "דמלא", "חלב", "ועוד", "מקום", "חלב", "מעיין", "הוא"]

def words : List String := paragraph15 ++ paragraph16
abbrev childPure (oneSuck dropLeft : Bool) := oneSuck || !dropLeft
abbrev objections (mouthFull spring : Nat) : Nat := mouthFull + spring

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 10).take 4 = ["אמר", "רב", "נחמן", "אמר"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 14).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rava» then decide ((words.drop 27).take 3 = ["אמר", "רבא", "שתי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 7 = ["שינק", "בתקיפה", "אחת", "לא", "הניח", "טיפה", "מלוכלכת"]) ∧
    (childPure true d = true ∧ childPure false d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 3 = ["שתי", "תשובות", "בדבר"]) ∧
    (objections 1 1 = 2 ∧ objections a b = b + a) := by
  refine ⟨by decide, ?_⟩
  unfold objections
  omega

end Talmud.NursingInOneStrongSuck
