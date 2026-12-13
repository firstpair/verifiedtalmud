import VerifiedTalmud.Catalog
/-! 119a:8. Index Shiloh, Nob, Gibeon and the permanent Temple from zero. The single collision in Rav Yosef’s grouping for Rabbi Yehuda is Nob with Gibeon. Each of the three period indices has a representative among the four places. The grouping concerns second tithe in Rabbi Yehuda’s reading. -/
namespace Talmud.YehudaAndTheThreeSanctuaries
open Catalog

def words : List String := ["מכלל", "דלרבי", "יהודה", "קרב", "אין", "דהאמר", "רב", "אדא", "בר", "מתנה", "מעשר", "שני", "ומעשר", "בהמה", "נאכלין", "בנוב", "וגבעון", "לדברי", "רבי", "יהודה", "והא", "בעי", "בירה", "ולאו", "תני", "רב", "יוסף", "שלש", "בירות", "הן", "שילה", "ונוב", "וגבעון", "ובית", "עולמים", "הוא", "תני", "לה", "והוא", "אמר", "לה", "לאכילת", "מעשר", "שני", "ואליב'", "דרבי", "יהודה:"]

def grouped (place : Nat) := if place = 2 then 1 else if place = 3 then 2 else place

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 2 = ["רבי", "יהודה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 25).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (x y : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 27).take 8 = ["שלש", "בירות", "הן", "שילה", "ונוב", "וגבעון", "ובית", "עולמים"]) ∧
    (x < y → y ≤ 3 → (grouped x = grouped y ↔ x = 1 ∧ y = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold grouped
  repeat' first | split | omega

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 41).take 3 = ["לאכילת", "מעשר", "שני"]) ∧
    (∀ t : Nat, t < 3 → ∃ x, x < 4 ∧ grouped x = t) := by
  refine ⟨by decide, ?_⟩
  intro t ht
  have h : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨3, by decide⟩

end Talmud.YehudaAndTheThreeSanctuaries
