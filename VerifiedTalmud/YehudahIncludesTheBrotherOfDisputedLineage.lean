import VerifiedTalmud.Catalog
/-! 22a:12. Test only the kinship requirement with the other conditions fixed. The accepted reading includes a mamzer. The analogy would add a lineage requirement to brotherhood. -/
namespace Talmud.YehudahIncludesTheBrotherOfDisputedLineage
open Catalog

def words : List String := ["גמ׳", "מכל", "מקום", "לאתויי", "מאי", "אמר", "רב", "יהודה", "לאתויי", "ממזר", "פשיטא", "אחיו", "הוא", "מהו", "דתימא", "לילף", "אחוה", "אחוה", "מבני", "יעקב", "מה", "להלן", "כשרין", "ולא", "פסולין", "אף", "כאן", "כשרין", "ולא", "פסולין", "קמ\"ל"]

abbrev counts (analogy brother mamzer : Bool) := brother && !(analogy && mamzer)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «jacob» then decide ((words.drop 19).take 1 = ["יעקב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 8).take 2 = ["לאתויי", "ממזר"]) ∧
    (counts false true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 15).take 5 = ["לילף", "אחוה", "אחוה", "מבני", "יעקב"] ∧
     (words.drop 25).take 6 = ["אף", "כאן", "כשרין", "ולא", "פסולין", "קמ\"ל"]) ∧
    ((counts true b m ≠ counts false b m) ↔ b = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

end Talmud.YehudahIncludesTheBrotherOfDisputedLineage
