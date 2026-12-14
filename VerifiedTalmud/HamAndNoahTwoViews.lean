import VerifiedTalmud.Catalog
/-! 70a:18. View 1 is that he castrated him, view 2 that he sodomized him. Rav and Shmuel each hold one of them; the Gemara does not say which. The other Sage holds view 2; the two views differ. -/
namespace Talmud.HamAndNoahTwoViews
open Catalog

def words : List String := ["רב", "ושמואל", "חד", "אמר", "סרסו", "וח\"א", "רבעו"]

abbrev views : List Nat := [1, 2]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["רב", "ושמואל", "חד", "אמר", "סרסו"]) ∧
    (views.length = 2 ∧ 1 ∈ views) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 1 = ["רבעו"]) ∧
    (2 ∈ views ∧ views ≠ [1]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HamAndNoahTwoViews
