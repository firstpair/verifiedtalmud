import VerifiedTalmud.Catalog
/-! 28b:1. The flags mark Rabbi Meir’s view and that an expert approved the blemish. Since it was slaughtered not on an expert’s word, it is forbidden. Even if the blemish was a valid one, Rabbi Meir forbids the meat; that can only be a penalty. -/
namespace Talmud.FirstbornSlaughteredWithoutAnExpert
open Catalog

def words : List String := ["מתני'", "נמי", "דיקא", "ר'", "מאיר", "אומר", "הואיל", "ונשחט", "שלא", "על", "פי", "מומחה", "אסור", "שמע", "מינה", "קנסא", "קא", "קניס", "רבי", "מאיר", "שמע", "מינה"]

abbrev forbidden (meirView expertApproved : Bool) : Bool := meirView && !expertApproved
abbrev isPenalty (meirView blemishValid : Bool) : Bool := meirView && blemishValid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 7 = ["הואיל", "ונשחט", "שלא", "על", "פי", "מומחה", "אסור"]) ∧
    (forbidden true false = true ∧ forbidden m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 5 = ["קנסא", "קא", "קניס", "רבי", "מאיר"]) ∧
    (isPenalty true true = true ∧ isPenalty false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FirstbornSlaughteredWithoutAnExpert
