import VerifiedTalmud.Catalog
/-! 48b:3. Isolate what transfer to the agents accomplishes on its own. Terumah marks the contested consequence. Other possible grounds are held aside. Compare the two readings for a single consequence of delivery under the Mishnah’s assumptions. -/
namespace Talmud.AssiTransferScope
open Catalog

def words : List String := ["מסר", "האב", "לשלוחי", "הבעל", "הרי", "היא", "ברשות", "הבעל", "וכו':", "אמר", "רב", "מסירתה", "לכל", "חוץ", "מתרומה", "ורב", "אסי", "אמר", "אף", "לתרומה"]

abbrev transfers (view : Person) (delivered terumah : Bool) := delivered && (!terumah || decide (view = «rav-assi»))

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 1 = ["רב"]) else
  if p = «rav-assi» then decide ((words.drop 16).take 1 = ["אסי"]) else
  false

theorem textualCase (d t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 9).take 6 = ["אמר", "רב", "מסירתה", "לכל", "חוץ", "מתרומה"] ∧
     (words.drop 15).take 5 = ["ורב", "אסי", "אמר", "אף", "לתרומה"]) ∧
    (transfers «rav» d t ≠ transfers «rav-assi» d t ↔ d = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

theorem consequence (d t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 0).take 8 = ["מסר", "האב", "לשלוחי", "הבעל", "הרי", "היא", "ברשות", "הבעל"]) ∧
    ((transfers «rav» d t && transfers «rav-assi» d t) = true ↔ d = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

end Talmud.AssiTransferScope
