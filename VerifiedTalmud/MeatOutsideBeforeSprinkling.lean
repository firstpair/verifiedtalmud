import VerifiedTalmud.Catalog
/-! 7b:17–19. For meat of lesser sanctity after sprinkling, record misuse liability and permission to eat. Assume no other disqualification. Follow Hanina’s distinction in reading Akiva. An effect for purposes of burning does not restore consumption. -/
namespace Talmud.MeatOutsideBeforeSprinkling
open Catalog

def paragraph17 : List String := ["מעילה", "הוא", "דליכא", "הא", "איסורא", "איכא", "ואמאי", "הא", "ממונא", "דבעלים", "הוא"]
def paragraph18 : List String := ["אמר", "ר'", "חנינא", "ליוצאין", "ור\"ע", "היא"]
def paragraph19 : List String := ["כי", "אמר", "ר\"ע", "זריקה", "מועלת", "ליוצא", "לשריפה"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev afterSprinkling (outside : Bool) := (false,!outside)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 12).take 2 = ["ר'", "חנינא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 19).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 6 = ["מעילה", "הוא", "דליכא", "הא", "איסורא", "איכא"] ∧
     (words.drop 11).take 6 = ["אמר", "ר'", "חנינא", "ליוצאין", "ור\"ע", "היא"]) ∧
    (afterSprinkling o = (false,false) ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 7 = ["כי", "אמר", "ר\"ע", "זריקה", "מועלת", "ליוצא", "לשריפה"]) ∧
    (¬ ((afterSprinkling true).1 = false → (afterSprinkling true).2 = true)) := by
  refine ⟨by decide, ?_⟩
  simp

end Talmud.MeatOutsideBeforeSprinkling
