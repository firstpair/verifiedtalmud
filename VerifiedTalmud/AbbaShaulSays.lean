import VerifiedTalmud.Catalog
/-! 13b:16. Yes. Abba Shaul. -/
namespace Talmud.AbbaShaulSays
open Catalog

def words : List String := ["תניא", "אבא", "שאול", "אומר"]

abbrev says4960 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 1).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 0).take 1 = ["תניא"]) ∧
    (says4960 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 1).take 3 = ["אבא", "שאול", "אומר"]) ∧
    (says4960 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbaShaulSays
