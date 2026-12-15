import VerifiedTalmud.Catalog
/-! 23b:1. The flags mark that his ruling matches the first tanna and that the Gemara asks about it. Rabbi Akiva’s view seems the same as the first tanna’s. On the first tanna’s view, an unenclosed garden is permitted only up to two beit se’a; an enclosed one at any size. -/
namespace Talmud.AkivaSameAsTheFirstTanna
open Catalog

def words : List String := ["רבי", "עקיבא", "היינו", "תנא", "קמא"]

abbrev sameAs (p : Person) (sameRuling : Bool) (asked : Bool) : Bool := decide (p = «rabbi-akiva») && sameRuling && asked
abbrev differs (enclosedForResidence : Bool) (size : Nat) : Bool := enclosedForResidence || decide (size ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 1 = ["עקיבא"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["רבי", "עקיבא", "היינו", "תנא", "קמא"]) ∧
    (sameAs «rabbi-akiva» s a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["רבי", "עקיבא", "היינו", "תנא", "קמא"]) ∧
    (differs false 2 = true ∧ differs false 3 = false ∧ differs true 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaSameAsTheFirstTanna
