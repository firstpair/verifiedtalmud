import VerifiedTalmud.Catalog
/-! 111a:7. Rabbi Elazar reads the verse as a conditional address to Israel. The warning invokes the two animals from the verse only in the other branch. -/
namespace Talmud.GazellesAndTheOath
open Catalog

def words : List String := ["(שיר", "השירים", "ב,", "ז)", "בצבאות", "או", "באילות", "השדה", "אמר", "רבי", "אלעזר", "אמר", "להם", "הקב\"ה", "לישראל", "אם", "אתם", "מקיימין", "את", "השבועה", "מוטב", "ואם", "לאו", "אני", "מתיר", "את", "בשרכם", "כצבאות", "וכאילות", "השדה"]

abbrev response118 (kept : Bool) := if kept then "מוטב" else "כצבאות וכאילות השדה"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 9).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 6 = ["אם", "אתם", "מקיימין", "את", "השבועה", "מוטב"]) ∧
    (response118 k = "מוטב" ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 21).take 9 = ["ואם", "לאו", "אני", "מתיר", "את", "בשרכם", "כצבאות", "וכאילות", "השדה"]) ∧
    (response118 k = "כצבאות וכאילות השדה" ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.GazellesAndTheOath
