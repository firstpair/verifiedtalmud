import VerifiedTalmud.Catalog
/-! 55a:13. Rabbi Yehuda ben Beteira takes the destination as Canaan. The catalog uses its first entry for this name on this page. The river crossed is excluded on this reading. The proposed dispute remains under discussion. -/
namespace Talmud.JordanAndDestination
open Catalog

def words : List String := ["לימא", "כתנאי", "(במדבר", "לג,", "נא)", "כי", "אתם", "עוברים", "את", "הירדן", "ארצה", "כנען", "ארצה", "ארץ", "כנען", "ולא", "הירדן", "ארץ", "כנען", "דברי", "ר'", "יהודה", "בן", "בתירה"]

abbrev land540 (river : Bool) := !river

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((words.drop 20).take 4 = ["ר'", "יהודה", "בן", "בתירה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 12).take 3 = ["ארצה", "ארץ", "כנען"]) ∧
    (land540 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 15).take 4 = ["ולא", "הירדן", "ארץ", "כנען"]) ∧
    (land540 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JordanAndDestination
