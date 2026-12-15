import VerifiedTalmud.Catalog
/-! 11a:3–4. Treat the ordinary example as one in which removal would not render the animal a tereifa. Test extension to the whole animal. Use the proposed distinction based on the consequence of removal. The model is limited to the objection and its answer. -/
namespace Talmud.TheLimbWhoseRemovalIsDecisive
open Catalog

def paragraph3 : List String := ["אי", "רבי", "יהודה", "אברין", "מי", "קדשי", "הא", "לר'", "יהודה", "לית", "ליה", "האומר", "רגלה", "של", "זו", "עולה", "כולה", "עולה"]
def paragraph4 : List String := ["אמר", "ליה", "הכא", "במאי", "עסקינן", "בדבר", "העושה", "אותה", "טרפה"]

def words : List String := paragraph3 ++ paragraph4
abbrev extendsToWhole (rendersTereifa applyReply : Bool) := rendersTereifa && applyReply

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["אי", "רבי", "יהודה", "אברין", "מי", "קדשי"] ∧
     (words.drop 11).take 7 = ["האומר", "רגלה", "של", "זו", "עולה", "כולה", "עולה"]) ∧
    (extendsToWhole false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 7 = ["הכא", "במאי", "עסקינן", "בדבר", "העושה", "אותה", "טרפה"]) ∧
    (extendsToWhole t true ≠ extendsToWhole t false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheLimbWhoseRemovalIsDecisive
