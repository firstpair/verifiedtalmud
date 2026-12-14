import VerifiedTalmud.Catalog
/-! 74a:11–12. One pomegranate of Badan falls into ten thousand others. Number the successive mixtures from one. Permission begins with the third. -/
namespace Talmud.BadanPomegranateTransfers
open Catalog

def paragraph11 : List String := ["תנאי", "היא", "דתניא", "ר'", "יהודה", "אומר", "רימוני", "באדן", "אוסרין", "בכל", "שהוא", "כיצד", "נפל", "אחד", "מהן", "לתוך", "ריבוא", "ומריבוא", "לריבוא", "אסורין"]
def paragraph12 : List String := ["ר\"ש", "בן", "יהודה", "אומר", "משום", "ר\"ש", "לריבוא", "אסורין", "ומריבוא", "לשלשה", "ומשלשה", "למקום", "אחר", "מותר"]

def words : List String := paragraph11 ++ paragraph12


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["יהודה", "אומר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 8 = ["נפל", "אחד", "מהן", "לתוך", "ריבוא", "ומריבוא", "לריבוא", "אסורין"]) ∧
    (n = 1 + 10000 → n = 10001) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 8 = ["לריבוא", "אסורין", "ומריבוא", "לשלשה", "ומשלשה", "למקום", "אחר", "מותר"]) ∧
    (t = 3 → 2 < t ∧ t - 2 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BadanPomegranateTransfers
