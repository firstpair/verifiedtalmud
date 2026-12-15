import VerifiedTalmud.Catalog
/-! 38a:8. Locate the disputed word, the comparison in Leviticus, and the Aramaic rendering in order. A positive move changes location. This analogy supplies no independent lexical proof of exile. -/
namespace Talmud.LeapingAndTheReadingOfExile
open Catalog

def words : List String := ["ומאי", "משמע", "דהאי", "ויתר", "לישנא", "דאגלויי", "הוא", "כתיב", "הכא", "ויתר", "גוים", "וכתיב", "התם", "(ויקרא", "יא,", "כא)", "לנתר", "בהן", "על", "הארץ", "ומתרגם", "לקפצא", "בהון", "על", "ארעא"]

abbrev parallels := (words.idxOf "ויתר",words.idxOf "לנתר",words.idxOf "לקפצא")
abbrev shifted (x y : Nat) := x ≠ y

theorem textualCase  :
    ((words.drop 7).take 4 = ["כתיב", "הכא", "ויתר", "גוים"] ∧
     (words.drop 16).take 4 = ["לנתר", "בהן", "על", "הארץ"] ∧
     (words.drop 20).take 5 = ["ומתרגם", "לקפצא", "בהון", "על", "ארעא"]) ∧
    (parallels.1 < parallels.2.1 ∧ parallels.2.1 < parallels.2.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x d : Nat) :
    ((words.drop 16).take 9 = ["לנתר", "בהן", "על", "הארץ", "ומתרגם", "לקפצא", "בהון", "על", "ארעא"]) ∧
    (shifted x (x+d) ↔ 0 < d) := by
  refine ⟨by decide, ?_⟩
  unfold shifted
  omega

end Talmud.LeapingAndTheReadingOfExile
