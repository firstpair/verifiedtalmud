import VerifiedTalmud.Catalog
/-! 72a:6. The flag says whose view; no distinction. Distinguishes. -/
namespace Talmud.EliezerAndYehoshuaDistinguish
open Catalog

def words : List String := ["לר'", "אליעזר", "לא", "שני", "ליה", "לר'", "יהושע", "דשני", "ליה", "לישני", "ליה", "הכי"]

abbrev distinguishes4220 (yehoshua : Bool) : Bool := yehoshua

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 2 = ["לר'", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 2 = ["לר'", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 5 = ["לר'", "אליעזר", "לא", "שני", "ליה"]) ∧
    (distinguishes4220 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 4 = ["לר'", "יהושע", "דשני", "ליה"]) ∧
    (distinguishes4220 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezerAndYehoshuaDistinguish
