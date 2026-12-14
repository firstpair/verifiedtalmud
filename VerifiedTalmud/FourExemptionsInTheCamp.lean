import VerifiedTalmud.Catalog
/-! 17a:15–16. Wood from anywhere, ritual hand-washing, demai, and eiruv: one each, four in all. Where soldiers of the camp were killed, there they are buried. The first flag says he was killed, the second that he belonged to the camp. -/
namespace Talmud.FourExemptionsInTheCamp
open Catalog

def paragraph15 : List String := ["מתני׳", "ארבעה", "דברים", "פטרו", "במחנה", "מביאין", "עצים", "מ\"מ", "ופטורין", "מרחיצת", "ידים", "ומדמאי", "ומלערב:"]
def paragraph16 : List String := ["גמ׳", "ת\"ר", "מחנה", "היוצאת", "למלחמת", "הרשות", "מותרין", "בגזל", "עצים", "יבשים", "ר'", "יהודה", "בן", "תימא", "אומר", "אף", "חונין", "בכל", "מקום", "ובמקום", "שנהרגו", "שם", "נקברין:"]

def words : List String := paragraph15 ++ paragraph16
abbrev exemptions (wood washing demai eruv : Nat) : Nat := wood + washing + demai + eruv
abbrev buriedThere (killed inCamp : Bool) : Bool := killed && inCamp

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-tema» then decide ((words.drop 23).take 5 = ["ר'", "יהודה", "בן", "תימא", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «yehudah-b-tema» = true ∧
     (words.drop 1).take 4 = ["ארבעה", "דברים", "פטרו", "במחנה"]) ∧
    (exemptions 1 1 1 1 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «yehudah-b-tema» = true ∧
     (words.drop 28).take 7 = ["אף", "חונין", "בכל", "מקום", "ובמקום", "שנהרגו", "שם"]) ∧
    (buriedThere true true = true ∧ buriedThere false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FourExemptionsInTheCamp
