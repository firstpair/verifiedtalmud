import VerifiedTalmud.Catalog
/-! 30a:18–20. Place Friday six days after the preceding Sabbath. If both dates are available, anticipation and taking the next Sabbath differ by exactly a week. For Friday, the following Sabbath is five days closer than the preceding one. This compares distances without deciding the interpretation of the teaching. -/
namespace Talmud.PappaAndTheFridayBeforePurim
open Catalog

def paragraph18 : List String := ["תנן", "בשניה", "זכור", "והא", "כי", "מיקלע", "ריש", "ירחא", "בשבת", "מיקלע", "פורים", "בערב", "שבת", "וקתני", "בשניה", "זכור", "אמר", "רב", "פפא", "מאי", "שניה", "שניה", "להפסקה"]
def paragraph19 : List String := ["תא", "שמע", "איזו", "שבת", "שניה", "כל", "שחל", "פורים", "להיות", "בתוכה", "ואפילו", "בערב", "שבת", "מאי", "לאו", "ערב", "שבת", "דומיא", "דתוכה", "מה", "תוכה", "מקדימין", "אף", "ערב", "שבת", "מקדימין"]
def paragraph20 : List String := ["אמר", "שמואל", "בה", "וכן", "תנא", "דבי", "שמואל", "בה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
def earlier (friday : Nat) := friday - 6
def following (friday : Nat) := friday + 1

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 17).take 2 = ["רב", "פפא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 50).take 1 = ["שמואל"]) else
  false

theorem textualCase (f : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["מיקלע", "פורים", "בערב", "שבת"] ∧
     (words.drop 21).take 2 = ["שניה", "להפסקה"] ∧
     (words.drop 42).take 3 = ["מה", "תוכה", "מקדימין"]) ∧
    (6 ≤ f → earlier f + 7 = following f) := by
  refine ⟨by decide, ?_⟩
  unfold earlier following
  omega

theorem consequence (f : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 3 = ["ואפילו", "בערב", "שבת"] ∧
     (words.drop 49).take 3 = ["אמר", "שמואל", "בה"] ∧
     (words.drop 52).take 5 = ["וכן", "תנא", "דבי", "שמואל", "בה"]) ∧
    (6 ≤ f → f - earlier f = following f - f + 5) := by
  refine ⟨by decide, ?_⟩
  unfold earlier following
  omega

end Talmud.PappaAndTheFridayBeforePurim
