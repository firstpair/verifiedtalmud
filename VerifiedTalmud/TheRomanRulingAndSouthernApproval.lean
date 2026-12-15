import VerifiedTalmud.Catalog
/-! 58a:16. Read the abbreviation following the aligned Eliezer son of Yosei, a catalog alias of Elazar son of Yose. True represents the prohibitive ruling given in Rome. Approval preserves the original decision. Its direction comes from לאיסור earlier in the report. -/
namespace Talmud.TheRomanRulingAndSouthernApproval
open Catalog

def words : List String := ["היתה", "פושטתו", "וכו'", "תניא", "אר\"א", "בר'", "יוסי", "דבר", "זה", "הוריתי", "בעיר", "רומי", "לאיסור", "וכשבאתי", "אצל", "חכמים", "שבדרום", "אמרו", "לי", "יפה", "הוריתה"]

abbrev teacher := «rabbi-elazar-b-yose»
abbrev endorsed (original approval : Bool) := if approval then some original else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 4).take 3 = ["אר\"א", "בר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 9).take 4 = ["הוריתי", "בעיר", "רומי", "לאיסור"] ∧
     (words.drop 15).take 6 = ["חכמים", "שבדרום", "אמרו", "לי", "יפה", "הוריתה"]) ∧
    (teacher = «rabbi-elazar-b-yose» ∧ endorsed true true = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 19).take 2 = ["יפה", "הוריתה"]) ∧
    (endorsed r true = some true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheRomanRulingAndSouthernApproval
