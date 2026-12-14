import VerifiedTalmud.Catalog
/-! 2b:16. Rabbi Oshaya counts thirteen and Rabbi Ḥiyya twenty-four. The informer and one who renders an offering piggul. -/
namespace Talmud.ThirteenAndTwentyFour
open Catalog

def words : List String := ["לאפוקי", "מדרבי", "אושעיא", "דאמר", "י\"ג", "אבות", "נזיקין", "הן", "ולר'", "אושעיא", "מניינא", "למה", "לי", "לאפוקי", "מדרבי", "חייא", "דאמר", "כ\"ד", "אבות", "נזיקין", "ולר'", "חייא", "מנינא", "למה", "לי", "לאפוקי", "מסור", "ומפגל"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 2).take 1 = ["אושעיא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 15).take 1 = ["חייא"]) else
  false

theorem textualCase (o h : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 5).take 3 = ["אבות", "נזיקין", "הן"]) ∧
    (o = 13 → h = 24 → o < h ∧ h - o = 11) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m p : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 25).take 3 = ["לאפוקי", "מסור", "ומפגל"]) ∧
    (m = 1 → p = 1 → m + p = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirteenAndTwentyFour
