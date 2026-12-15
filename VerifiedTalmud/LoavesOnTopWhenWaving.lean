import VerifiedTalmud.Catalog
/-! 62a:1–2. Items are numbered by height: 1 the sacrificial portions on the palm, 2 the breast and thigh, 3 the loaves. At the inauguration ram the verse places the matza on the fats and on the right thigh, so the bread is highest. -/
namespace Talmud.LoavesOnTopWhenWaving
open Catalog

def paragraph1 : List String := ["כיצד", "עושה", "מניח", "אימורין", "על", "פיסת", "היד", "וחזה", "ושוק", "עליהן", "ובכל", "מקום", "שיש", "לחם", "הלחם", "מלמעלה"]
def paragraph2 : List String := ["היכא", "אמר", "רב", "פפא", "במלואים"]

def words : List String := paragraph1 ++ paragraph2
abbrev layer (item : Nat) : Nat := item

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 19).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 8 = ["מניח", "אימורין", "על", "פיסת", "היד", "וחזה", "ושוק", "עליהן"]) ∧
    (layer 1 < layer 2 ∧ layer 2 < layer 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 17).take 4 = ["אמר", "רב", "פפא", "במלואים"]) ∧
    (layer 3 > layer 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoavesOnTopWhenWaving
