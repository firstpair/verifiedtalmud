import VerifiedTalmud.Catalog
/-! 69b:16–17. He derives it from the word “carcass”. The first flag is that the bird is kosher; the second that its prohibition is that of a carcass. Only a bird whose prohibition is that of a carcass imparts impurity when swallowed; a non-kosher bird, forbidden for another reason, does not. The first flag is that the bird is kosher; the second that its prohibition is that of a carcass. -/
namespace Talmud.YehudaOnTheCarcassOfAnImpureBird
open Catalog

def paragraph16 : List String := ["עוף", "טמא", "לר'", "יהודה", "מנבילה", "נפקא", "ליה"]
def paragraph17 : List String := ["דתניא", "רבי", "יהודה", "אומר", "יכול", "תהא", "נבלת", "עוף", "טמא", "מטמאה", "בגדים", "אבית", "הבליעה", "ת\"ל", "(ויקרא", "כב,", "ח)", "נבלה", "וטרפה", "לא", "יאכל", "מי", "שאיסורו", "משום", "בל", "תאכל", "נבילה", "יצא", "זה", "שאין", "איסורו", "משום", "בל", "תאכל", "נבילה", "אלא", "משום", "בל", "תאכל", "טמא"]

def words : List String := paragraph16 ++ paragraph17
abbrev swallowImpure (kosherBird : Bool) (forbiddenAsCarcass : Bool) : Bool := kosherBird && forbiddenAsCarcass

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["עוף", "טמא", "לר'", "יהודה", "מנבילה", "נפקא", "ליה"]) ∧
    (swallowImpure true true = true ∧ swallowImpure false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 13 = ["מי", "שאיסורו", "משום", "בל", "תאכל", "נבילה", "יצא", "זה", "שאין", "איסורו", "משום", "בל", "תאכל"]) ∧
    (swallowImpure k false = false ∧ swallowImpure true true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.YehudaOnTheCarcassOfAnImpureBird
