import VerifiedTalmud.Catalog
/-! 44b:15–16. First flag: the ox has an owner; second: the view of Rabbi Yehuda. The first tanna stones every listed ox; Rabbi Yehuda exempts the ox of the wilderness, the consecrated ox and the ox of a convert who died without heirs, which have no owner. The word ox appears seven times in the passage; beyond the basic case six more are included, and Rabbi Yehuda exempts three of those six. -/
namespace Talmud.SevenOxenAndOwnerlessCattle
open Catalog

def paragraph15 : List String := ["מתני׳", "שור", "האשה", "ושור", "היתומים", "שור", "האפוטרופוס", "שור", "המדבר", "שור", "ההקדש", "שור", "הגר", "שמת", "ואין", "לו", "יורשין", "הרי", "אלו", "חייבין", "מיתה", "ר'", "יהודה", "אומר", "שור", "המדבר", "שור", "ההקדש", "שור", "הגר", "שמת", "פטורין", "מן", "המיתה", "לפי", "שאין", "להם", "בעלים"]
def paragraph16 : List String := ["גמ׳", "ת\"ר", "שור", "שור", "שבעה", "להביא", "שור", "האשה", "שור", "היתומים", "שור", "האפוטרופוס", "שור", "המדבר", "שור", "ההקדש", "שור", "הגר", "שמת", "ואין", "לו", "יורשין", "ר'", "יהודה", "אומר", "שור", "המדבר", "שור", "ההקדש", "שור", "הגר", "שמת", "ואין", "לו", "יורשין", "פטורין", "מן", "המיתה", "לפי", "שאין", "להם", "בעלים"]

def words : List String := paragraph15 ++ paragraph16
abbrev liable (hasOwner yehudaView : Bool) : Bool := !yehudaView || hasOwner
abbrev mentions : Nat := 7
abbrev yehudaExempt : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 4 = ["הרי", "אלו", "חייבין", "מיתה"]) ∧
    (liable o false = true ∧ liable true true = true ∧ liable false true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 3 = ["שור", "שור", "שבעה"]) ∧
    (mentions - 1 = 6 ∧ mentions - 1 - yehudaExempt = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenOxenAndOwnerlessCattle
