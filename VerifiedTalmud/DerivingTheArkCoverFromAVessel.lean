import VerifiedTalmud.Catalog
/-! 5a:9–10. The flags mark whether the source and the target are vessels. A dimension of a vessel is learned only from a vessel, and the crown is a finish of a vessel, not a vessel. If the border was below and held up the tabletop it counts as part of the vessel (first flag true) and the derivation stands; for the one who places it above, it is only a finish and the derivation fails. -/
namespace Talmud.DerivingTheArkCoverFromAVessel
open Catalog

def paragraph9 : List String := ["ונילף", "מזר", "דאמר", "מר", "זר", "משהו", "דנין", "כלי", "מכלי", "ואין", "דנין", "כלי", "מהכשר", "כלי", "אי", "הכי", "מסגרת", "נמי", "הכשר", "כלי", "הוא", "מסגרתו", "למטה", "היתה"]
def paragraph10 : List String := ["הניחא", "למאן", "דאמר", "מסגרתו", "למטה", "היתה", "אלא", "למאן", "דאמר", "מסגרתו", "למעלה", "היתה", "מאי", "איכא", "למימר", "האי", "הכשר", "כלי", "הוא"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayDerive (sourceIsVessel targetIsVessel : Bool) : Bool := sourceIsVessel && targetIsVessel

theorem textualCase (t : Bool) :
    ((words.drop 6).take 8 = ["דנין", "כלי", "מכלי", "ואין", "דנין", "כלי", "מהכשר", "כלי"]) ∧
    (mayDerive false t = false ∧ mayDerive true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b : Bool) :
    ((words.drop 30).take 9 = ["אלא", "למאן", "דאמר", "מסגרתו", "למעלה", "היתה", "מאי", "איכא", "למימר"]) ∧
    (mayDerive b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DerivingTheArkCoverFromAVessel
