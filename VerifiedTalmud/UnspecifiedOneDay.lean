import VerifiedTalmud.Catalog
/-! 75b:17. Measure the required service in days. An explicit one-day condition has length one, and the unspecified condition is given the same length. Compare the days performed with each requirement under Rav Ashi’s equation. -/
namespace Talmud.UnspecifiedOneDay
open Catalog

def words : List String := ["רב", "אשי", "אמר", "כל", "סתם", "נמי", "כמפרש", "יום", "אחד", "דמי"]

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 1 = ["אשי"]) else
  false

theorem textualCase (e s : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 7 = ["כל", "סתם", "נמי", "כמפרש", "יום", "אחד", "דמי"]) ∧
    (e = 1 → s = e → s = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d s e : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 3 = ["כמפרש", "יום", "אחד"]) ∧
    (d = 1 → s = 1 → e = 1 → s ≤ d ∧ e ≤ d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.UnspecifiedOneDay
