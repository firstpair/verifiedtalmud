import VerifiedTalmud.Catalog
/-! 45b:14–16. The flags mark that the bread was brought and Rabbi Akiva’s view. He derives “shall be” from “shall be”: without the bread the lambs are invalid. As there the bread is meant, so here: with the bread the lambs are valid; without Rabbi Akiva’s derivation they would be valid anyway. -/
namespace Talmud.BreadHoldsBackTheLambs
open Catalog

def paragraph14 : List String := ["הלחם", "מעכב", "את", "הכבשים:", "מ\"ט", "דר\"ע"]
def paragraph15 : List String := ["גמר", "יהיו", "מתהיינה"]
def paragraph16 : List String := ["מה", "להלן", "לחם", "אף", "כאן", "לחם"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev lambsValid (breadBrought akivaView : Bool) : Bool := breadBrought || !akivaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 5).take 1 = ["דר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 3 = ["גמר", "יהיו", "מתהיינה"]) ∧
    (lambsValid false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 6 = ["מה", "להלן", "לחם", "אף", "כאן", "לחם"]) ∧
    (lambsValid true a = true ∧ lambsValid b false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BreadHoldsBackTheLambs
