import VerifiedTalmud.Catalog
/-! 23b:9–10. For the stricter interpretation of Rabbi Shimon’s view, prohibit the new layer when a prior prohibition is already operating. Hold all other possible exceptions out of the comparison. Under the reply, holiness of the offspring begins at birth together with the other prohibition. In the absence of layering, shifting one onset by a nonnegative delay works only at zero. -/
namespace Talmud.SimultaneousAtTheBirthOfTheOffspring
open Catalog

def paragraph9 : List String := ["ולמ\"ד", "בקדשים", "נמי", "אין", "איסור", "חל", "על", "איסור", "כל", "חלב", "לה'", "מאי", "עביד", "ליה"]
def paragraph10 : List String := ["מוקים", "ליה", "בולדי", "קדשים", "דקסברי", "ולדי", "קדשים", "בהוייתן", "יהו", "קדושים", "דתרוייהו", "בהדדי", "אתו:"]

def words : List String := paragraph9 ++ paragraph10
def context23bp8 : List String := ["אלא", "תנאי", "היא", "ואליבא", "דר\"ש", "דאיכא", "דאמרי", "בקדשים", "איסור", "חל", "על", "איסור", "וא\"ד", "בקדשים", "נמי", "אין", "איסור", "חל", "על", "איסור"]
def compatible (stack : Bool) (first second : Nat) :=
  stack = true ∨ first = second
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context23bp8.drop 4).take 1 = ["דר\"ש"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 5 = ["אין", "איסור", "חל", "על", "איסור"] ∧
     (words.drop 8).take 3 = ["כל", "חלב", "לה'"]) ∧
    (a < b → ¬ compatible false a b) := by
  refine ⟨by decide, ?_⟩
  simp [compatible] <;> omega

theorem consequence (birth delay : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 2 = ["בולדי", "קדשים"] ∧
     (words.drop 21).take 3 = ["בהוייתן", "יהו", "קדושים"] ∧
     (words.drop 24).take 3 = ["דתרוייהו", "בהדדי", "אתו:"]) ∧
    (compatible false birth (birth + delay) ↔ delay = 0) := by
  refine ⟨by decide, ?_⟩
  simp [compatible]

end Talmud.SimultaneousAtTheBirthOfTheOffspring
