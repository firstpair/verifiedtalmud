import VerifiedTalmud.Catalog
/-! 67b:6. Exhibit one ordered selection from the quoted words. Use medial mem in the expansion for the final mem of the headword. Check the literal initials separately from the selective wordplay. No etymological claim is assumed. -/
namespace Talmud.LettersOfKeshafim
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "למה", "נקרא", "שמן", "כשפים", "שמכחישין", "פמליא", "של", "מעלה:"]

abbrev pick (i j : Nat) := words[i]!.toList[j]?
abbrev initials := [pick 7 0, pick 8 0, pick 9 0, pick 10 0]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["למה", "נקרא", "שמן", "כשפים"] ∧
     (words.drop 7).take 4 = ["שמכחישין", "פמליא", "של", "מעלה:"]) ∧
    (words[6]! = "כשפים" ∧ [pick 7 2, pick 7 5, pick 8 0, pick 8 3, pick 10 0] = "כשפימ".toList.map some) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["שמכחישין", "פמליא", "של", "מעלה:"]) ∧
    (initials = "שפשמ".toList.map some ∧ initials ≠ words[6]!.toList.map some) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LettersOfKeshafim
