import VerifiedTalmud.Catalog
/-! 9a:8–9. The first flag marks an act forbidden for appearance’s sake and the second Beit Shammai’s view. On Rav Ḥanan bar Ami’s account only Beit Shammai forbid such acts even in private. The first flag marks spreading them in the sun and the second doing so facing the public. The first tanna permits it away from the public; Rabbi Shimon forbids even that. Rabbi Shimon is the Tanna Rabbi Shimon bar Yoḥai; the bracketed Rabbi Eliezer is left unnamed. -/
namespace Talmud.ClothesSpreadAwayFromThePublic
open Catalog

def paragraph8 : List String := ["לימא", "רב", "דאמר", "כבית", "שמאי"]
def paragraph9 : List String := ["תנאי", "היא", "דתניא", "שוטחן", "בחמה", "אבל", "לא", "כנגד", "העם", "רבי", "(אליעזר)", "ורבי", "שמעון", "אוסרין"]

def words : List String := paragraph8 ++ paragraph9
abbrev forbiddenInPrivate (appearanceBan shammaiView : Bool) := appearanceBan && shammaiView
abbrev maySpread (inSun facingPublic : Bool) := inSun && !facingPublic

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["לימא", "רב", "דאמר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 3 = ["ורבי", "שמעון", "אוסרין"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["לימא", "רב", "דאמר", "כבית", "שמאי"]) ∧
    (forbiddenInPrivate b true = b ∧ forbiddenInPrivate b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 6 = ["שוטחן", "בחמה", "אבל", "לא", "כנגד", "העם"]) ∧
    (maySpread true false = true ∧ maySpread s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ClothesSpreadAwayFromThePublic
