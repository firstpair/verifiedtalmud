import VerifiedTalmud.Catalog
/-! 66b:11–12. Rava reads the verse as excluding the act. The other side treats the act as nothing, so no verse is needed. The discussion assigns one phrase and then asks about the other. -/
namespace Talmud.SharpenedActExclusion
open Catalog

def paragraph11 : List String := ["ואידך", "ההיא", "ומתו", "גם", "שניהם", "מאי", "דריש", "ביה", "אמר", "רבא", "למעוטי", "מעשה", "חידודים", "ואידך", "מעשה", "חידודים", "לאו", "כלום", "היא"]
def paragraph12 : List String := ["ואידך", "האי", "לבדו", "מאי", "דריש", "ביה"]

def words : List String := paragraph11 ++ paragraph12
abbrev needsVerse (significant : Bool) := significant

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 3 = ["למעוטי", "מעשה", "חידודים"] ∧
     (words.drop 14).take 5 = ["מעשה", "חידודים", "לאו", "כלום", "היא"]) ∧
    (needsVerse s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v u : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 20).take 5 = ["האי", "לבדו", "מאי", "דריש", "ביה"]) ∧
    (v = 2 → u = 1 → v - u = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SharpenedActExclusion
