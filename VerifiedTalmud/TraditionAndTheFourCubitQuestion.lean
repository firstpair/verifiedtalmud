import VerifiedTalmud.Catalog
/-! 96b:14. The first coordinate represents throwing and the second carrying. Evidence limited to throwing leaves carrying unexplained. The general tradition covers both modes of movement in the public domain regardless of the proposed derivation for throwing. -/
namespace Talmud.TraditionAndTheFourCubitQuestion
open Catalog

def words : List String := ["ותו", "מעביר", "ד'", "אמות", "ברה\"ר", "מנלן", "דמחייב", "אלא", "כל", "ד'", "אמות", "ברה\"ר", "גמרא", "גמירי", "לה:"]

abbrev explains157 (throwOnly tradition : Bool) := (throwOnly || tradition, tradition)

theorem textualCase (t : Bool) :
    ((words.drop 0).take 7 = ["ותו", "מעביר", "ד'", "אמות", "ברה\"ר", "מנלן", "דמחייב"]) ∧
    (explains157 t false = (t,false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t r : Bool) :
    ((words.drop 7).take 8 = ["אלא", "כל", "ד'", "אמות", "ברה\"ר", "גמרא", "גמירי", "לה:"]) ∧
    (explains157 t r = (true,true) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

end Talmud.TraditionAndTheFourCubitQuestion
