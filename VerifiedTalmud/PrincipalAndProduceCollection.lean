import VerifiedTalmud.Catalog
/-! 15a:2–3. Number the reading “by law” 1 and the reading “in kind” 2. Each sage declines the other’s reading. Value 1 stands for liened property and 0 for free property. The buyer’s claim for principal goes to liened property; the robbed owner’s claim for produce goes to free property. -/
namespace Talmud.PrincipalAndProduceCollection
open Catalog

def paragraph2 : List String := ["רבא", "לא", "אמר", "כרבה", "בר", "רב", "הונא", "הרי", "היא", "יוצאה", "מתחת", "ידו", "בדינא", "משמע", "ורבה", "בר", "רב", "הונא", "לא", "אמר", "כרבא", "הרי", "היא", "יוצאה", "מתחת", "ידו", "בעינא", "משמע"]
def paragraph3 : List String := ["רב", "אשי", "אמר", "לצדדין", "קתני", "כגון", "שגזל", "שדה", "מחבירו", "מלאה", "פירות", "ואכל", "את", "הפירות", "ומכר", "את", "השדה", "בא", "לוקח", "לגבות", "קרן", "גובה", "מנכסים", "משועבדים", "בא", "נגזל", "לגבות", "פירות", "גובה", "מנכסים", "בני", "חורין"]

def words : List String := paragraph2 ++ paragraph3
abbrev source (claimIsPrincipal : Bool) : Nat := if claimIsPrincipal then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "לא", "אמר"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 3).take 4 = ["כרבה", "בר", "רב", "הונא"]) else
  if p = «rav-ashi» then decide ((words.drop 28).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (x y : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 2 = ["בדינא", "משמע"] ∧
     (words.drop 26).take 2 = ["בעינא", "משמע"]) ∧
    (x = 1 → y = 2 → x ≠ y) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 45).take 7 = ["בא", "לוקח", "לגבות", "קרן", "גובה", "מנכסים", "משועבדים"] ∧
     (words.drop 52).take 8 = ["בא", "נגזל", "לגבות", "פירות", "גובה", "מנכסים", "בני", "חורין"]) ∧
    (source c = 1 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PrincipalAndProduceCollection
