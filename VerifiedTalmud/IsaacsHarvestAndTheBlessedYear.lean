import VerifiedTalmud.Catalog
/-! 112a:10. Use the hundredfold continuation of Genesis 26:12 supplied by the translation of the abbreviated citation. The arithmetic contrasts the ordinary year with the cited exceptional year for Isaac. -/
namespace Talmud.IsaacsHarvestAndTheBlessedYear
open Catalog

def words : List String := ["והני", "מילי", "שלא", "בברכותיה", "אבל", "בברכותיה", "כתיב", "(בראשית", "כו,", "יב)", "ויזרע", "יצחק", "בארץ", "ההיא", "וגו'"]

abbrev harvest59 (normal : Nat) (blessed : Bool) := if blessed then 100*normal else normal

def inPassage (p : Person) : Bool :=
  if p = «isaac» then decide ((words.drop 11).take 1 = ["יצחק"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «isaac» = true ∧
     (words.drop 0).take 7 = ["והני", "מילי", "שלא", "בברכותיה", "אבל", "בברכותיה", "כתיב"] ∧
     (words.drop 10).take 4 = ["ויזרע", "יצחק", "בארץ", "ההיא"]) ∧
    (harvest59 n true = 50000 ↔ n = 500) := by
  refine ⟨by decide, ?_⟩
  simp [harvest59] <;> omega

theorem consequence (n : Nat) :
    (inPassage «isaac» = true ∧
     (words.drop 4).take 10 = ["אבל", "בברכותיה", "כתיב", "(בראשית", "כו,", "יב)", "ויזרע", "יצחק", "בארץ", "ההיא"]) ∧
    (harvest59 n true = harvest59 n false ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  simp [harvest59] <;> omega

end Talmud.IsaacsHarvestAndTheBlessedYear
