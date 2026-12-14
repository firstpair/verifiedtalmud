import VerifiedTalmud.Catalog
/-! 46b:12–15. They are waved, left until their form is spoiled, and burned. The flags say sheep were brought with them and that the rabbinic decree applies. By Torah law they come to be eaten; the Sages forbade it lest next year, when sheep are available, people eat the loaves without them, not knowing that the sheep are what permit them. -/
namespace Talmud.TwoLoavesWithoutSheep
open Catalog

def paragraph12 : List String := ["תנו", "רבנן", "שתי", "הלחם", "הבאות", "בפני", "עצמן", "יונפו", "ותעובר", "צורתן", "ויצאו", "לבית", "השריפה"]
def paragraph13 : List String := ["מה", "נפשך", "אי", "לאכילה", "אתיין", "ליכלינהו", "אי", "לשריפה", "אתיין", "לשרפינהו", "לאלתר", "למה", "להו", "עיבור", "צורה"]
def paragraph14 : List String := ["אמר", "רבה", "לעולם", "לאכילה", "אתיין", "גזירה", "שמא", "יזדמנו", "להן", "כבשים", "לשנה", "הבאה", "ויאמרו", "אשתקד", "לא", "אכלנו", "לחם", "בלא", "כבשים", "עכשיו", "נמי", "ניכול"]
def paragraph15 : List String := ["ואינהו", "לא", "ידעי", "דאשתקד", "לא", "הוו", "כבשים", "אינהו", "שריין", "נפשייהו", "השתא", "דאיכא", "כבשים", "כבשים", "הוא", "דשרו", "להו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev loavesEaten (withSheep rabbinicDecree : Bool) : Bool := withSheep || !rabbinicDecree

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 28).take 3 = ["אמר", "רבה", "לעולם"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 6 = ["יונפו", "ותעובר", "צורתן", "ויצאו", "לבית", "השריפה"]) ∧
    (loavesEaten false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 33).take 7 = ["גזירה", "שמא", "יזדמנו", "להן", "כבשים", "לשנה", "הבאה"]) ∧
    (loavesEaten false false = true ∧ loavesEaten true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoLoavesWithoutSheep
