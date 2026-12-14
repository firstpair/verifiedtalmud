import VerifiedTalmud.Catalog
/-! 22b:14. Code lifting as one and burning as two. The Gemara derives from the translation that the Mishna’s term for raising beacons means burning. -/
namespace Talmud.BeaconsMeanBurning
open Catalog

def words : List String := ["גמ׳", "מאי", "משמע", "דמשיאין", "לישנא", "דיקוד", "הוא", "דכתיב", "(שמואל", "ב", "ה,", "כא)", "וישאם", "דוד", "ואנשיו", "ומתרגמינן", "ואוקדינן", "דוד"]

abbrev sense (aramaic : Bool) : Nat := if aramaic then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 13).take 2 = ["דוד", "ואנשיו"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     (words.drop 15).take 3 = ["ומתרגמינן", "ואוקדינן", "דוד"]) ∧
    (sense true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     (words.drop 4).take 3 = ["לישנא", "דיקוד", "הוא"]) ∧
    (sense true ≠ sense false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeaconsMeanBurning
