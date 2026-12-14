import VerifiedTalmud.Catalog
/-! 50a:16–17. This world has one blessing for good tidings and another for bad; the world to come has only the first. Subtract the single blessing of the world to come from the two of this world. -/
namespace Talmud.OneBlessingInTheWorldToCome
open Catalog

def paragraph16 : List String := ["(זכריה", "יד,", "ט)", "והיה", "ה'", "למלך", "על", "כל", "הארץ", "ביום", "ההוא", "יהיה", "ה'", "אחד", "ושמו", "אחד", "אטו", "האידנא", "לאו", "אחד", "הוא"]
def paragraph17 : List String := ["אמר", "רבי", "אחא", "בר", "חנינא", "לא", "כעולם", "הזה", "העולם", "הבא", "העולם", "הזה", "על", "בשורות", "טובות", "אומר", "ברוך", "הטוב", "והמטיב", "ועל", "בשורות", "רעות", "אומר", "ברוך", "דיין", "האמת", "לעולם", "הבא", "כולו", "הטוב", "והמטיב"]

def words : List String := paragraph16 ++ paragraph17
abbrev blessings (worldToCome : Bool) : Nat := if worldToCome then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 23).take 3 = ["אחא", "בר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 16).take 5 = ["אטו", "האידנא", "לאו", "אחד", "הוא"]) ∧
    (blessings false = 2 ∧ blessings true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (now later : Nat) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 47).take 5 = ["לעולם", "הבא", "כולו", "הטוב", "והמטיב"]) ∧
    (now = 2 → later = 1 → now - later = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OneBlessingInTheWorldToCome
