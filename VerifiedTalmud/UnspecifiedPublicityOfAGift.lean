import VerifiedTalmud.Catalog
/-! 41a:1. True selects Rav Ashi and false Ravina. Record concern about concealment, without inferring actual concealment. Hold the deed fixed and compare only the stated concern. -/
namespace Talmud.UnspecifiedPublicityOfAGift
open Catalog

def words : List String := ["סתמא", "מאי", "רבינא", "אמר", "לא", "חיישינן", "רב", "אשי", "אמר", "חיישינן", "והלכתא", "חיישינן:"]

abbrev concern (ashi : Bool) := ashi
abbrev ruling := true

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 6).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 12 = ["סתמא", "מאי", "רבינא", "אמר", "לא", "חיישינן", "רב", "אשי", "אמר", "חיישינן", "והלכתא", "חיישינן:"]) ∧
    (concern a = ruling ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 2).take 8 = ["רבינא", "אמר", "לא", "חיישינן", "רב", "אשי", "אמר", "חיישינן"]) ∧
    (¬ ∃ verdict : Bool, concern true = verdict ∧ concern false = verdict) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnspecifiedPublicityOfAGift
