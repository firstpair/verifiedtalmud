import VerifiedTalmud.Catalog
/-! 23a:4–5. The fifth week is the first without a restriction. Let f count the festivals since the death. The first view waits until three have passed and Rabbi Yehuda permits at the third. -/
namespace Talmud.MournerWeeksAndFestivals
open Catalog

def paragraph4 : List String := ["רבי", "יהודה", "אומר", "לא", "הוצרכו", "לומר", "שבת", "ראשונה", "לא", "יצא", "מפתח", "ביתו", "שהרי", "הכל", "נכנסין", "לביתו", "לנחמו", "אלא", "שניה", "אינו", "יוצא", "מפתח", "ביתו", "שלישית", "יוצא", "ואינו", "יושב", "במקומו", "רביעית", "יושב", "במקומו", "ואינו", "מדבר", "חמישית", "הרי", "הוא", "ככל", "אדם"]
def paragraph5 : List String := ["ת\"ר", "כל", "שלשים", "יום", "לנישואין", "מתה", "אשתו", "אסור", "לישא", "אשה", "אחרת", "עד", "שיעברו", "עליו", "שלשה", "רגלים", "רבי", "יהודה", "אומר", "רגל", "ראשון", "ושני", "אסור", "שלישי", "מותר"]

def words : List String := paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (r : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 5 = ["חמישית", "הרי", "הוא", "ככל", "אדם"]) ∧
    (r + 1 = 5 → r = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 5 = ["עד", "שיעברו", "עליו", "שלשה", "רגלים"] ∧
     (words.drop 57).take 6 = ["רגל", "ראשון", "ושני", "אסור", "שלישי", "מותר"]) ∧
    (f = 3 → 3 ≤ f ∧ ¬ 3 < f) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MournerWeeksAndFestivals
