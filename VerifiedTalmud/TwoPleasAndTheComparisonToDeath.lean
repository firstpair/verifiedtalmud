import VerifiedTalmud.Catalog
/-! 5a:19. Following the aligned identifications, record speaker, addressee and subject. Aaron asks Moses on behalf of Miriam. Rachel speaks to Jacob about herself. The comparisons with death are figurative. The Numbers appeal concerns a third person. In Genesis the speaker is herself the subject. In neither exchange is the addressee the subject. -/
namespace Talmud.TwoPleasAndTheComparisonToDeath
open Catalog

def words : List String := ["סומא", "דכתיב", "(איכה", "ג,", "ו)", "במחשכים", "הושיבני", "כמתי", "עולם", "מצורע", "דכתיב", "(במדבר", "יב,", "יב)", "אל", "נא", "תהי", "כמת", "ומי", "שאין", "לו", "בנים", "דכתיב", "(בראשית", "ל,", "א)", "הבה", "לי", "בנים", "ואם", "אין", "מתה", "אנכי"]

abbrev plea1503 (numbers : Bool) := if numbers then («aaron»,«moses»,«miriam») else («rachel»,«jacob»,«rachel»)
abbrev concernsSelf1503 (n : Bool) := (plea1503 n).1 = (plea1503 n).2.2
def inPassage (p : Person) : Bool := [«aaron»,«moses»,«miriam»,«rachel»,«jacob»].contains p

theorem textualCase  :
    (inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «miriam» = true ∧
     inPassage «rachel» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 5).take 4 = ["במחשכים", "הושיבני", "כמתי", "עולם"] ∧
     (words.drop 9).take 9 = ["מצורע", "דכתיב", "(במדבר", "יב,", "יב)", "אל", "נא", "תהי", "כמת"] ∧
     (words.drop 26).take 7 = ["הבה", "לי", "בנים", "ואם", "אין", "מתה", "אנכי"]) ∧
    (¬ concernsSelf1503 true ∧ concernsSelf1503 false ∧ (plea1503 true).2.1 ≠ (plea1503 false).2.1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «miriam» = true ∧
     inPassage «rachel» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 14).take 4 = ["אל", "נא", "תהי", "כמת"] ∧
     (words.drop 26).take 7 = ["הבה", "לי", "בנים", "ואם", "אין", "מתה", "אנכי"]) ∧
    ((plea1503 n).2.1 ≠ (plea1503 n).2.2 ∧ (concernsSelf1503 n ↔ n = false)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TwoPleasAndTheComparisonToDeath
