import VerifiedTalmud.Catalog
/-! 24a:3. Two inferences from a separate statement about Rabbi Yose ben HaMeshullam. -/
namespace Talmud.WholeChapterRuling
open Catalog

def words : List String := ["אשמעינן", "הלכה", "כר'", "יוסי", "לאשמועינן", "דאדרבן", "שמעון", "בן", "גמליאל", "קאי", "ופלוגתא", "דברייתא", "לאו", "פלוגתא", "היא"]

def reference (p : Person) := if p = «rabbi-yose-b-hameshullam» then (words.drop 3).take 1 else
  if p = «rabban-shimon-b-gamliel-(ii)» then (words.drop 6).take 3 else []
theorem distinction : reference «rabbi-yose-b-hameshullam» = ["יוסי"] ∧
    reference «rabban-shimon-b-gamliel-(ii)» = ["שמעון","בן","גמליאל"] ∧ words[9]? = some "קאי" := by decide
theorem dissent : (reference «rabban-shimon-b-gamliel-(ii)»).length = 3 ∧
    words.drop 10 = ["ופלוגתא","דברייתא","לאו","פלוגתא","היא"] := by decide

end Talmud.WholeChapterRuling
