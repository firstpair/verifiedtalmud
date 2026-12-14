import VerifiedTalmud.Catalog
/-! 105a:8–11. One side reads the plural word as two offerings and the other reads the singular word as one. The teaching requires one offering for the singular wording. The inference gives two for the plural. -/
namespace Talmud.KindsOfMealOffering
open Catalog

def paragraph8 : List String := ["מנחה", "מין", "המנחה", "[וכו']:", "בעי", "רב", "פפא", "מיני", "מנחה", "מהו"]
def paragraph9 : List String := ["כיון", "דאמר", "מיני", "תרתי", "קאמר", "ומאי", "מנחה", "דכולה", "מנחות", "נמי", "מנחה", "מיקריין", "דכתיב", "(ויקרא", "ז,", "א)", "וזאת", "תורת", "המנחה"]
def paragraph10 : List String := ["או", "דלמא", "כיון", "דאמר", "מנחה", "חדא", "מנחה", "קאמר", "ומאי", "מיני", "מנחה", "הכי", "קאמר", "ממיני", "מנחה", "חדא", "מנחה", "עלי"]
def paragraph11 : List String := ["תא", "שמע", "מנחה", "מין", "מנחה", "יביא", "אחת", "הא", "מיני", "מנחה", "שתים"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 6).take 1 = ["פפא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 10).take 5 = ["כיון", "דאמר", "מיני", "תרתי", "קאמר"] ∧
     (words.drop 34).take 3 = ["חדא", "מנחה", "קאמר"]) ∧
    (a = 2 → b = 1 → a - b = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (one two : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 49).take 9 = ["מנחה", "מין", "מנחה", "יביא", "אחת", "הא", "מיני", "מנחה", "שתים"]) ∧
    (one = 1 → two = one + 1 → two = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.KindsOfMealOffering
