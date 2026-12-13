import VerifiedTalmud.Catalog
/-! 30a:7–9. Compare two reading orders for Ki Tissa. Both end with one reader reading the opening portion. When the first six also read it, total text read increases by precisely the length of that opening. If the opening is nonempty, the two orders cannot give the same amount read even though the number of readers is identical. The length difference itself recovers the length of the repeated portion. -/
namespace Talmud.AbayeAndTheRepeatedReadingOfKiTissa
open Catalog

def paragraph7 : List String := ["חל", "להיות", "בכי", "תשא", "עצמה", "א\"ר", "יצחק", "נפחא", "קרו", "שיתא", "מן", "ועשית", "עד", "ויקהל", "וחד", "קרי", "מכי", "תשא", "עד", "ועשית"]
def paragraph8 : List String := ["מתקיף", "לה", "אביי", "השתא", "אמרי", "למפרע", "הוא", "דקרי", "אלא", "אמר", "אביי", "קרו", "שיתא", "עד", "ויקהל", "וחד", "תני", "וקרי", "מכי", "תשא", "עד", "ועשית"]
def paragraph9 : List String := ["תניא", "כוותיה", "דאביי", "חל", "להיות", "בכי", "תשא", "עצמה", "קורין", "אותה", "וכופלין", "אותה:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def firstPass (repeatOpening : Bool) (opening rest : Nat) := rest + if repeatOpening then opening else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 6).take 2 = ["יצחק", "נפחא"]) else
  if p = «abaye» then decide ((words.drop 22).take 1 = ["אביי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 6 = ["קרו", "שיתא", "מן", "ועשית", "עד", "ויקהל"] ∧
     (words.drop 29).take 6 = ["אמר", "אביי", "קרו", "שיתא", "עד", "ויקהל"] ∧
     (words.drop 50).take 4 = ["קורין", "אותה", "וכופלין", "אותה:"]) ∧
    (firstPass true a b + a = firstPass false a b + a + a) := by
  refine ⟨by decide, ?_⟩
  simp [firstPass]

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 25).take 3 = ["למפרע", "הוא", "דקרי"] ∧
     (words.drop 35).take 7 = ["וחד", "תני", "וקרי", "מכי", "תשא", "עד", "ועשית"]) ∧
    ((firstPass true a b = firstPass false a b ↔ a = 0) ∧ firstPass true a b - firstPass false a b = a) := by
  refine ⟨by decide, ?_⟩
  simp [firstPass] <;> omega

end Talmud.AbayeAndTheRepeatedReadingOfKiTissa
