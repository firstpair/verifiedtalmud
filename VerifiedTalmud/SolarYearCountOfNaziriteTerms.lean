import VerifiedTalmud.Catalog
/-! 8a:5. Use the edition’s 365-day solar year as a count of separate terms. Measure progress in completed terms. Identify the completion boundary alone. No causal connection with the reported death is assumed. -/
namespace Talmud.SolarYearCountOfNaziriteTerms
open Catalog

def words : List String := ["הריני", "נזיר", "כמנין", "ימות", "החמה", "מונה", "נזירות", "כמנין", "ימות", "החמה", "אמר", "רבי", "יהודה", "מעשה", "היה", "כיון", "שהשלים", "מת:"]

abbrev completeTerms (done : Nat) := 365 ≤ done
abbrev leftToObserve (done : Nat) := 365 - done

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 10 = ["הריני", "נזיר", "כמנין", "ימות", "החמה", "מונה", "נזירות", "כמנין", "ימות", "החמה"]) ∧
    (n ≤ 365 → n + leftToObserve n = 365) := by
  refine ⟨by decide, ?_⟩
  unfold leftToObserve; omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 8 = ["אמר", "רבי", "יהודה", "מעשה", "היה", "כיון", "שהשלים", "מת:"]) ∧
    (¬ completeTerms n ∧ completeTerms (n+1) ↔ n = 364) := by
  refine ⟨by decide, ?_⟩
  unfold completeTerms; omega

end Talmud.SolarYearCountOfNaziriteTerms
