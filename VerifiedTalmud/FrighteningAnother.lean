import VerifiedTalmud.Catalog
/-! 24b:11. Exempt in court; the flag says whether he held him. Liable. -/
namespace Talmud.FrighteningAnother
open Catalog

def words : List String := ["א\"ל", "שאני", "אדם", "דכיון", "דבר", "דעת", "הוא", "איהו", "מיבעית", "נפשיה", "כדתניא", "המבעית", "את", "חבירו", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים", "כיצד", "תקע", "באזנו", "וחרשו", "פטור", "אחזהו", "ותקע", "באזנו", "וחרשו", "חייב"]

abbrev liableInCourt2961 (heldHim : Bool) : Bool := heldHim

theorem textualCase  :
    ((words.drop 11).take 9 = ["המבעית", "את", "חבירו", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"]) ∧
    (liableInCourt2961 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 5 = ["אחזהו", "ותקע", "באזנו", "וחרשו", "חייב"]) ∧
    (liableInCourt2961 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FrighteningAnother
