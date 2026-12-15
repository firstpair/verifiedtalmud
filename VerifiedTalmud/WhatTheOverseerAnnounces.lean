import VerifiedTalmud.Catalog
/-! 27b:9. Keep the alternative attribution explicit without treating the two names as joint authors. Compare the announced time with the omitted reference to the two logs. The omission forms a challenge. -/
namespace Talmud.WhatTheOverseerAnnounces
open Catalog

def words : List String := ["אמר", "מר", "זוטרא", "ואיתימא", "רב", "אשי", "והא", "אנן", "לא", "תנן", "הכי", "אמר", "להם", "הממונה", "צאו", "וראו", "אם", "הגיע", "זמן", "השחיטה", "ואילו", "זמן", "שני", "גזירי", "עצים", "לא", "קתני"]

abbrev alternatives := (words.drop 1).take 5
abbrev announcement := (words.drop 14).take 6

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 1).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 6 = ["אמר", "מר", "זוטרא", "ואיתימא", "רב", "אשי"]) ∧
    (alternatives = ["מר","זוטרא","ואיתימא","רב","אשי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 6 = ["צאו", "וראו", "אם", "הגיע", "זמן", "השחיטה"] ∧
     (words.drop 20).take 7 = ["ואילו", "זמן", "שני", "גזירי", "עצים", "לא", "קתני"]) ∧
    (announcement = ["צאו","וראו","אם","הגיע","זמן","השחיטה"] ∧ words.getLast? = some "קתני") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatTheOverseerAnnounces
