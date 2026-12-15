import VerifiedTalmud.Catalog
/-! 22b:13. The opening names Rav Yosef and then uses the possessive construction. The next clause is unfinished in this paragraph. The edition renders the objects as small palms. Only the opening word of the relative clause follows them here. -/
namespace Talmud.YosefsSmallPalmsAtTheBreak
open Catalog

def words : List String := ["רב", "יוסף", "הוה", "ליה", "הנהו", "תאלי", "דהוו"]

abbrev opening := words.take 2
abbrev objects := (words.drop 4).take 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 4 = ["רב", "יוסף", "הוה", "ליה"]) ∧
    (opening = ["רב","יוסף"] ∧ (words.drop 2).take 2 = ["הוה","ליה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 3 = ["הנהו", "תאלי", "דהוו"]) ∧
    (objects = ["הנהו","תאלי"] ∧ words.drop 6 = ["דהוו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YosefsSmallPalmsAtTheBreak
