import VerifiedTalmud.Catalog
/-! 12b:7. Assume the verse itself names two garments, the tunic and the trousers. The derivation adds the mitre and the belt. Take four garments as the full set of an ordinary priest. This count comes from outside the paragraph. -/
namespace Talmud.AshRemovalGarments
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "אף", "אנן", "נמי", "תנינא", "(ויקרא", "ו,", "ג)", "על", "בשרו", "מה", "תלמוד", "לומר", "ילבש", "להביא", "מצנפת", "ואבנט", "להרמת", "הדשן", "דברי", "ר'", "יהודה"]

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 1 = ["יהודה"]) else
  false

theorem textualCase (named added : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 5 = ["להביא", "מצנפת", "ואבנט", "להרמת", "הדשן"]) ∧
    (named = 2 → added = 2 → named + added = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (total named : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 3 = ["דברי", "ר'", "יהודה"]) ∧
    (total = 4 → named = 2 → total - named = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AshRemovalGarments
