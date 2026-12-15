import VerifiedTalmud.Catalog
/-! 27a:6–7. The number counts trees bought in another’s field. With two he brings but does not recite; with three he acquires land and recites. The number is the size of the land. Rabbi Akiva holds that land of any size obliges pe’a and first fruits and allows a prozbul. -/
namespace Talmud.TreesAndLandOfAnySize
open Catalog

def paragraph6 : List String := ["תא", "שמע", "קנה", "שני", "אילנות", "בתוך", "של", "חבירו", "מביא", "ואינו", "קורא", "הא", "שלשה", "מביא", "וקורא", "מאי", "לאו", "כל", "שהוא", "לא", "הכא", "נמי", "י\"ו", "אמה"]
def paragraph7 : List String := ["תא", "שמע", "ר\"ע", "אומר", "קרקע", "כל", "שהוא", "חייב", "בפאה", "ובבכורים", "וכותבין", "עליו", "פרוזבול"]

def words : List String := paragraph6 ++ paragraph7
abbrev recites (trees : Nat) : Bool := decide (3 ≤ trees)
abbrev obligatedLand (size : Nat) : Bool := decide (0 < size)
abbrev holds (p : Person) : Bool := decide (p = «rabbi-akiva»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 26).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 13 = ["קנה", "שני", "אילנות", "בתוך", "של", "חבירו", "מביא", "ואינו", "קורא", "הא", "שלשה", "מביא", "וקורא"]) ∧
    (recites 2 = false ∧ recites 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 26).take 8 = ["ר\"ע", "אומר", "קרקע", "כל", "שהוא", "חייב", "בפאה", "ובבכורים"]) ∧
    (holds «rabbi-akiva» = true ∧ obligatedLand 1 = true ∧ obligatedLand 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreesAndLandOfAnySize
