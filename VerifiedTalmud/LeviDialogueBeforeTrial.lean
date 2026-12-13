import VerifiedTalmud.Catalog
/-! 89b:14. Both age statements precede the response about a single limb, in the order eight days and then thirteen years. The units are distinct. The last three clause positions increase strictly. The reported challenge and response precede the scriptural trial. -/
namespace Talmud.LeviDialogueBeforeTrial
open Catalog

def words : List String := ["ר'", "לוי", "אמר", "אחר", "דבריו", "של", "ישמעאל", "ליצחק", "אמר", "לו", "ישמעאל", "ליצחק", "אני", "גדול", "ממך", "במצות", "שאתה", "מלת", "בן", "שמנת", "ימים", "ואני", "בן", "שלש", "עשרה", "שנה", "אמר", "לו", "ובאבר", "אחד", "אתה", "מגרה", "בי", "אם", "אומר", "לי", "הקב\"ה", "זבח", "עצמך", "לפני", "אני", "זובח", "מיד", "והאלהים", "נסה", "את", "אברהם"]

def stages : List Nat := [18, 22, 28, 37, 44]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 1).take 1 = ["לוי"]) else
  if p = «ishmael» then decide ((words.drop 6).take 1 = ["ישמעאל"]) else
  if p = «isaac» then decide ((words.drop 7).take 1 = ["ליצחק"]) else
  if p = «abraham» then decide ((words.drop 46).take 1 = ["אברהם"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-levi» = true ∧
     inPassage «ishmael» = true ∧
     inPassage «isaac» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 16).take 5 = ["שאתה", "מלת", "בן", "שמנת", "ימים"] ∧
     (words.drop 21).take 5 = ["ואני", "בן", "שלש", "עשרה", "שנה"]) ∧
    ((stages.take 3).Pairwise (· < ·) ∧ (stages.take 3).length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-levi» = true ∧
     inPassage «ishmael» = true ∧
     inPassage «isaac» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 28).take 5 = ["ובאבר", "אחד", "אתה", "מגרה", "בי"] ∧
     (words.drop 37).take 2 = ["זבח", "עצמך"] ∧
     (words.drop 42).take 5 = ["מיד", "והאלהים", "נסה", "את", "אברהם"]) ∧
    ((stages.drop 2).Pairwise (· < ·) ∧ stages.getLast?.getD 0 + 3 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviDialogueBeforeTrial
