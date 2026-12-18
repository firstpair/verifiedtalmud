import VerifiedTalmud.Catalog
/-! 105a:1. The Gemara proposes a defense of Ulla. With praise present in both, test whether a petition or other unrelated matter breaks the analogy. Track only the proposed exemption for pure praise. A request removes it only when the original text qualified. -/
namespace Talmud.UllaAndTheClosingOfHavdala
open Catalog

def words : List String := ["קשיא", "לעולא", "אמר", "לך", "עולא", "הא", "נמי", "כברכת", "המצות", "דמיא", "ברכת", "המצות", "מאי", "טעמא", "משום", "דהודאה", "היא", "הא", "נמי", "הודאה", "היא"]

abbrev exempt2016 (praise petition other : Bool) := praise && !petition && !other

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 4).take 1 = ["עולא"]) else
  false

theorem textualCase (p o : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 2).take 8 = ["אמר", "לך", "עולא", "הא", "נמי", "כברכת", "המצות", "דמיא"]) ∧
    (exempt2016 true p o = exempt2016 true false false ↔ p = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> decide

theorem consequence (h o : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 14).take 7 = ["משום", "דהודאה", "היא", "הא", "נמי", "הודאה", "היא"]) ∧
    (exempt2016 h false o ≠ exempt2016 h true o ↔ h = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

end Talmud.UllaAndTheClosingOfHavdala
