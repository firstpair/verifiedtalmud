import VerifiedTalmud.Catalog
/-! 28b:7. The flags mark cutting the veins during slaughter and afterwards. Since the veins are mentioned only to drain the blood, either time removes it. The first flag marks Rabbi Yehuda’s view, the second cutting the veins during slaughter. From the Rabbis’ argument it follows that he requires the cutting during slaughter. -/
namespace Talmud.VeinsCutDuringSlaughter
open Catalog

def words : List String := ["תא", "שמע", "אמרו", "לו", "לרבי", "יהודה", "מאחר", "שלא", "הוזכרו", "וורידין", "אלא", "להוציא", "מהן", "דם", "מה", "לי", "בשחיטה", "מה", "לי", "שלא", "בשחיטה", "מכלל", "דרבי", "יהודה", "סבר", "בשחיטה"]

abbrev bloodRemoved (cutDuring cutAfter : Bool) := cutDuring || cutAfter
abbrev yehudaRequires (yehudaView duringSlaughter : Bool) := !yehudaView || duringSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 15 = ["מאחר", "שלא", "הוזכרו", "וורידין", "אלא", "להוציא", "מהן", "דם", "מה", "לי", "בשחיטה", "מה", "לי", "שלא", "בשחיטה"]) ∧
    (bloodRemoved true a = true ∧ bloodRemoved false true = true ∧ bloodRemoved false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 5 = ["מכלל", "דרבי", "יהודה", "סבר", "בשחיטה"]) ∧
    (yehudaRequires true true = true ∧ yehudaRequires true false = false ∧ yehudaRequires false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.VeinsCutDuringSlaughter
