import VerifiedTalmud.Catalog
/-! 150b:13. Two kinds were given before this statement. The third kind is the deed the seller wrote in advance. -/
namespace Talmud.ThreeDeedsCount
open Catalog

def words : List String := ["ורב", "חייא", "בר", "אבין", "אמר", "רב", "הונא", "שלשה", "שטרות", "הן", "תרי", "הני", "דאמרן", "אידך", "אם", "קדם", "מוכר", "וכתב", "את", "השטר", "כאותה", "ששנינו"]

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 1).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rav-huna» then decide ((words.drop 6).take 1 = ["הונא"]) else
  false

theorem textualCase (p o : Nat) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 7).take 7 = ["שלשה", "שטרות", "הן", "תרי", "הני", "דאמרן", "אידך"]) ∧
    (p = 2 → p + o = 3 → o = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 14).take 6 = ["אם", "קדם", "מוכר", "וכתב", "את", "השטר"]) ∧
    (n = 3 → n - 1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeDeedsCount
