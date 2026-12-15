import VerifiedTalmud.Catalog
/-! 16b:1. To earthenware vessels, which are not defiled from their outer side. The flags mark an earthenware-like vessel and one whose inside is seen through its outside. Its inside is seen like its outside, so the outer side is treated as the inner; vessels that are not earthenware are defiled from outside anyway. -/
namespace Talmud.GlassLikeEarthenwareSeenThrough
open Catalog

def words : List String := ["רב", "אשי", "אמר", "לעולם", "לכלי", "חרס", "דמו", "ודקא", "קשיא", "לך", "לא", "ליטמו", "מגבן", "הואיל", "ונראה", "תוכו", "כברו"]

abbrev impureFromOutside (earthenware seenThrough : Bool) : Bool := !earthenware || seenThrough

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 4 = ["לעולם", "לכלי", "חרס", "דמו"]) ∧
    (impureFromOutside true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 13).take 4 = ["הואיל", "ונראה", "תוכו", "כברו"]) ∧
    (impureFromOutside true true = true ∧ impureFromOutside false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GlassLikeEarthenwareSeenThrough
