import VerifiedTalmud.Catalog
/-! 50b:15–17. The flag says the impurity in question is the severe one; view 0 is Rabbi Yoḥanan ben Nuri, view 1 the Rabbis. On his view no thought is needed for either impurity; everyone agrees none is needed for the severe one. The Rabbis answer that the severe impurity does not depend on thought at all, so the lenient impurity of food may still need it. Rava explains their words in the next line. -/
namespace Talmud.BirdCarcassAndThought
open Catalog

def paragraph15 : List String := ["א\"ר", "יוחנן", "בן", "נורי", "קל", "וחומר", "אם", "מטמאה", "טומאה", "חמורה", "שלא", "במחשבה", "לא", "תטמא", "טומאה", "קלה", "שלא", "במחשבה"]
def paragraph16 : List String := ["אמרו", "לו", "לא", "אם", "אמרת", "בטומאה", "חמורה", "שכן", "אינה", "יורדת", "לכך"]
def paragraph17 : List String := ["מאי", "אינה", "יורדת", "לכך", "אמר", "רבא", "הכי", "קאמרי", "ליה", "לא", "אם", "אמרת"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev needsThought (severe : Bool) (view : Nat) : Bool := if severe then false else view == 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 1).take 3 = ["יוחנן", "בן", "נורי"]) else
  if p = «rava» then decide ((words.drop 34).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 10 = ["אם", "מטמאה", "טומאה", "חמורה", "שלא", "במחשבה", "לא", "תטמא", "טומאה", "קלה"]) ∧
    (needsThought s 0 = false ∧ needsThought true 1 = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 9 = ["לא", "אם", "אמרת", "בטומאה", "חמורה", "שכן", "אינה", "יורדת", "לכך"]) ∧
    (needsThought false 1 = true ∧ needsThought false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdCarcassAndThought
