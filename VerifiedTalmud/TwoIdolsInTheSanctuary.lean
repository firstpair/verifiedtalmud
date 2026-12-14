import VerifiedTalmud.Catalog
/-! 28b:15–16. “The detestable thing that causes desolation”, in the singular; read alone it speaks of one idol. There were two; one fell on the other and broke its hand, and an inscription was found that said so. One of the two remained standing. -/
namespace Talmud.TwoIdolsInTheSanctuary
open Catalog

def paragraph15 : List String := ["העמיד", "צלם", "בהיכל", "מנלן", "דכתיב", "(דניאל", "יב,", "יא)", "ומעת", "הוסר", "התמיד", "ולתת", "שקוץ", "שומם"]
def paragraph16 : List String := ["וחד", "הוה", "והכתיב", "(דניאל", "ט,", "כז)", "ועל", "כנף", "שקוצים", "משומם", "אמר", "רבא", "תרי", "הוו", "ונפל", "חד", "על", "חבריה", "ותבריה", "ליה", "לידיה", "ואשתכח", "דהוה", "כתיב"]

def words : List String := paragraph15 ++ paragraph16
abbrev idols (singularVerse pluralVerse : Bool) : Nat := if pluralVerse then 2 else if singularVerse then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 24).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 11).take 3 = ["ולתת", "שקוץ", "שומם"]) ∧
    (idols true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 24).take 8 = ["אמר", "רבא", "תרי", "הוו", "ונפל", "חד", "על", "חבריה"]) ∧
    (idols true true = 2 ∧ idols true true - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoIdolsInTheSanctuary
