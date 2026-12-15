import VerifiedTalmud.Catalog
/-! 69b:20. The first flag marks a daughter, the second a son. By reasoning alone a daughter would be fit to be treated like a rebellious son. Rabbi Shimon of the baraita is taken to be Rabbi Shimon bar Yoḥai. The mishna, “a son and not a daughter”, which the baraita discusses, limits the penalty to a son. -/
namespace Talmud.ShouldADaughterBeRebellious
open Catalog

def words : List String := ["בן", "ולא", "בת:", "תניא", "אמר", "רבי", "שמעון", "בדין", "הוא", "שתהא", "בת", "ראויה", "להיות", "כבן", "סורר", "ומורה"]

abbrev fitByReason (daughter son : Bool) : Bool := daughter || son
abbrev punishedByVerse (daughter : Bool) : Bool := !daughter

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 9 = ["בדין", "הוא", "שתהא", "בת", "ראויה", "להיות", "כבן", "סורר", "ומורה"]) ∧
    (fitByReason true false = true ∧ fitByReason d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 1 = ["תניא"]) ∧
    (punishedByVerse true = false ∧ punishedByVerse false = true ∧ fitByReason true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShouldADaughterBeRebellious
