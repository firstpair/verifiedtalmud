import VerifiedTalmud.Catalog
/-! 2b:15. View 0 is the mishna; 16 answers that the tally excludes Rabbi Oshaya (view 1) and Rabbi Ḥiyya (view 2). Each tally excludes a longer list. -/
namespace Talmud.WhyCountFourPrimaryDamages
open Catalog

def words : List String := ["תו", "הא", "דתנן", "ד'", "אבות", "נזיקין", "מנינא", "למה", "לי"]

def context2bp16 : List String := ["לאפוקי", "מדרבי", "אושעיא", "דאמר", "י\"ג", "אבות", "נזיקין", "הן", "ולר'", "אושעיא", "מניינא", "למה", "לי", "לאפוקי", "מדרבי", "חייא", "דאמר", "כ\"ד", "אבות", "נזיקין", "ולר'", "חייא", "מנינא", "למה", "לי", "לאפוקי", "מסור", "ומפגל"]
abbrev tally2373 (view : Nat) : Nat := match view with | 0 => 4 | 1 => 13 | _ => 24
def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((context2bp16.drop 1).take 3 = ["מדרבי", "אושעיא", "דאמר"]) else
  if p = «rabbi-chiyya» then decide ((context2bp16.drop 14).take 3 = ["מדרבי", "חייא", "דאמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 3).take 3 = ["ד'", "אבות", "נזיקין"]) ∧
    (tally2373 0 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 6).take 3 = ["מנינא", "למה", "לי"]) ∧
    (tally2373 0 < tally2373 1 ∧ tally2373 1 < tally2373 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyCountFourPrimaryDamages
