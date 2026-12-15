import VerifiedTalmud.Catalog
/-! 24b:16–17. Rava pairs hand with hand for the handful, foot with foot for ḥalitza, and ear with ear for piercing: three analogies, six words. The Gemara asks why he needs them, given Rabba bar bar Ḥana’s derivation. The flags mark the removal of the handful and its sanctification in a vessel. One derivation serves each, so two are needed. -/
namespace Talmud.RavaPairsHandFootAndEar
open Catalog

def paragraph16 : List String := ["אלא", "הא", "דאמר", "רבא", "יד", "יד", "לקמיצה", "רגל", "רגל", "לחליצה", "אזן", "אזן", "לרציעה", "למה", "לי", "מדרבה", "בר", "בר", "חנה", "נפקא"]
def paragraph17 : List String := ["חד", "לקומץ", "וחד", "לקידוש", "קומץ"]

def words : List String := paragraph16 ++ paragraph17
abbrev wordsCompared (analogies : Nat) : Nat := 2 * analogies
abbrev derivationsNeeded (removal placing : Bool) : Nat := (if removal then 1 else 0) + (if placing then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["דאמר", "רבא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 15).take 4 = ["מדרבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 4).take 9 = ["יד", "יד", "לקמיצה", "רגל", "רגל", "לחליצה", "אזן", "אזן", "לרציעה"]) ∧
    (wordsCompared 3 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 20).take 5 = ["חד", "לקומץ", "וחד", "לקידוש", "קומץ"]) ∧
    (derivationsNeeded true true = 2 ∧ derivationsNeeded true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaPairsHandFootAndEar
