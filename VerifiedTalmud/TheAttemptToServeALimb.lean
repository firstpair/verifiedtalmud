import VerifiedTalmud.Catalog
/-! 7a:4. The recipient is Rabbi Hanina ben Gamliel from 7a:3. Model the completed feeding as an attempt followed by consumption. The correction retains only the attempt. The danger here is the household trying to serve a limb from a living animal. It is distinct from the recipient eating it. -/
namespace Talmud.TheAttemptToServeALimb
open Catalog

def words : List String := ["אלא", "בקשו", "להאכילו", "דבר", "גדול", "ומאי", "ניהו", "אבר", "מן", "החי"]

abbrev served1569 (attempt consumed : Bool) := attempt && consumed
abbrev danger1569 (attempt livingLimb : Bool) := attempt && livingLimb
def inPassage (p : Person) : Bool := [«rabbi-hanina-b-gamliel»].contains p

theorem textualCase (c : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 0).take 5 = ["אלא", "בקשו", "להאכילו", "דבר", "גדול"]) ∧
    (served1569 true c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a c : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 1).take 9 = ["בקשו", "להאכילו", "דבר", "גדול", "ומאי", "ניהו", "אבר", "מן", "החי"]) ∧
    ((danger1569 a true = true ∧ served1569 a c = false) ↔ a = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.TheAttemptToServeALimb
