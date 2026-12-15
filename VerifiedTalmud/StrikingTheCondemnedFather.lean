import VerifiedTalmud.Catalog
/-! 85a:8–10. First flag: the striker is his son; second: the man is condemned to death. The son is liable; another is exempt. Rav Ḥisda explains the baraita where they implore him to go out and he refuses; Rav Sheshet where they do not. The same flags. The condemned man is regarded as already dead, so another is exempt; striking an ordinary person still makes one liable. -/
namespace Talmud.StrikingTheCondemnedFather
open Catalog

def paragraph8 : List String := ["תא", "שמע", "היוצא", "ליהרג", "ובא", "בנו", "והכהו", "וקיללו", "חייב", "בא", "אחר", "והכהו", "וקיללו", "פטור", "והוינן", "בה", "מאי", "שנא", "בנו", "ומאי", "שנא", "אחר", "ואמר", "רב", "חסדא", "במסרבין", "בו", "לצאת", "ואינו", "יוצא"]
def paragraph9 : List String := ["רב", "ששת", "מוקי", "לה", "בשאין", "מסרבין", "בו", "לצאת"]
def paragraph10 : List String := ["אי", "הכי", "אחר", "נמי", "אחר", "גברא", "קטילא", "הוא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev liableForStriking (isSon condemned : Bool) : Bool := isSon || !condemned

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 24).take 1 = ["חסדא"]) else
  if p = «rav-sheshet» then decide ((words.drop 31).take 1 = ["ששת"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 9).take 5 = ["בא", "אחר", "והכהו", "וקיללו", "פטור"]) ∧
    (liableForStriking true true = true ∧ liableForStriking false true = false ∧ liableForStriking true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 42).take 4 = ["אחר", "גברא", "קטילא", "הוא"]) ∧
    (liableForStriking false false = true ∧ liableForStriking false true = false ∧ liableForStriking true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.StrikingTheCondemnedFather
