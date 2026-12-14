import VerifiedTalmud.Catalog
/-! 38b:10–11. The first flag marks a generous person, the second that he is given the cup. Only a generous person is given it. The flags mark a miserly owner of the trap and the birds’ seeing; the verse “in the eyes of every bird” teaches that birds avoid a miser’s bait, and not that of others. -/
namespace Talmud.CupOfBlessingForTheGenerous
open Catalog

def paragraph10 : List String := ["ואמר", "ריב\"ל", "אין", "נותנין", "כוס", "של", "ברכה", "לברך", "אלא", "לטוב", "עין", "שנאמר", "(משלי", "כב,", "ט)", "טוב", "עין", "הוא", "יבורך", "כי", "נתן", "מלחמו", "לדל", "אל", "תיקרי", "יבורך", "אלא", "יברך"]
def paragraph11 : List String := ["ואמר", "ר'", "יהושע", "בן", "לוי", "מנין", "שאפי'", "עופות", "מכירין", "בצרי", "העין", "שנאמר", "(משלי", "א,", "יז)", "כי", "חנם", "מזורה", "הרשת", "בעיני", "כל", "בעל", "כנף"]

def words : List String := paragraph10 ++ paragraph11
abbrev leadsGrace (goodEye handed : Bool) := !handed || goodEye
abbrev birdsShun (miser birdsSee : Bool) := miser && birdsSee

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 30).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 2).take 9 = ["אין", "נותנין", "כוס", "של", "ברכה", "לברך", "אלא", "לטוב", "עין"]) ∧
    (leadsGrace false true = false ∧ leadsGrace true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 35).take 4 = ["עופות", "מכירין", "בצרי", "העין"]) ∧
    (birdsShun true true = true ∧ birdsShun false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CupOfBlessingForTheGenerous
