import VerifiedTalmud.Catalog
/-! 39a:13–14. A plural means at least two. Rabba bar Rav Ḥanin, who asks, is not linked. The Gemara infers that the prohibition of mixed kinds does not apply to them. -/
namespace Talmud.BitterHerbsInOneBed
open Catalog

def paragraph13 : List String := ["א\"ל", "רבה", "בר", "רב", "חנין", "לאביי", "אימא", "מרור", "חד", "מרורים", "כתיב", "ואימא", "מרורים", "תרי", "דומיא", "דמצה", "מה", "מצה", "מינין", "הרבה", "אף", "מרור", "מינין", "הרבה"]
def paragraph14 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "אמר", "רב", "ירקות", "שאמרו", "חכמים", "שאדם", "יוצא", "בהן", "ידי", "חובתו", "בפסח", "כולן", "נזרעין", "בערוגה", "אחת", "למימרא", "דלית", "בהו", "משום", "כלאים"]

def words : List String := paragraph13 ++ paragraph14
abbrev mixedKindsConcern (oneBed : Bool) := !oneBed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["לאביי"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 25).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 29).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 3 = ["ואימא", "מרורים", "תרי"]) ∧
    (k ≥ 2 → k ≠ 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 40).take 4 = ["כולן", "נזרעין", "בערוגה", "אחת"]) ∧
    (mixedKindsConcern b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BitterHerbsInOneBed
