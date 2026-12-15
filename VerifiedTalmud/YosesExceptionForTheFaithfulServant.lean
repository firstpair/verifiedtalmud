import VerifiedTalmud.Catalog
/-! 16b:12. Compare the initial prohibition with Yose’s permission of the specified praise for a virtuous servant. Hold virtue fixed. The rejoinder concerns the high praise that Yose would allow. -/
namespace Talmud.YosesExceptionForTheFaithfulServant
open Catalog

def words : List String := ["תניא", "אידך", "עבדים", "ושפחות", "אין", "מספידין", "אותן", "ר'", "יוסי", "אומר", "אם", "עבד", "כשר", "הוא", "אומרים", "עליו", "הוי", "איש", "טוב", "ונאמן", "ונהנה", "מיגיעו", "אמרו", "לו", "אם", "כן", "מה", "הנחת", "לכשרים:"]

abbrev praise (yose virtuous : Bool) := yose && virtuous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 8).take 1 = ["יוסי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 5 = ["עבדים", "ושפחות", "אין", "מספידין", "אותן"] ∧
     (words.drop 10).take 6 = ["אם", "עבד", "כשר", "הוא", "אומרים", "עליו"]) ∧
    ((praise false v ≠ praise true v) ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 16).take 6 = ["הוי", "איש", "טוב", "ונאמן", "ונהנה", "מיגיעו"] ∧
     (words.drop 24).take 5 = ["אם", "כן", "מה", "הנחת", "לכשרים:"]) ∧
    (praise y true = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.YosesExceptionForTheFaithfulServant
