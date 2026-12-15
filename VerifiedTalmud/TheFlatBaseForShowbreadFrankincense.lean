import VerifiedTalmud.Catalog
/-! 64b:13. Contrast the ordinary Temple bowl with the special pair holding frankincense. Flat means a base on which the vessel can rest. Identify the exception by its use on the showbread, without modeling the physical probability of breakage. -/
namespace Talmud.TheFlatBaseForShowbreadFrankincense
open Catalog

def words : List String := ["ולא", "היו", "לבזיכין", "שוליים", "וכו':", "תנו", "רבנן", "כל", "הבזיכין", "שבמקדש", "לא", "היו", "להן", "שוליים", "חוץ", "מבזיכי", "לבונה", "של", "לחם", "הפנים", "שמא", "יניחום", "ויפרוס", "הלחם:"]

inductive Bowl where | ordinary | showbread deriving DecidableEq
abbrev flat (b : Bowl) := b = .showbread

theorem textualCase  :
    ((words.drop 7).take 7 = ["כל", "הבזיכין", "שבמקדש", "לא", "היו", "להן", "שוליים"]) ∧
    (¬ flat .ordinary ∧ ¬ (∀ b, ¬ flat b)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun h => h .showbread rfl⟩

theorem consequence (b : Bowl) :
    ((words.drop 14).take 10 = ["חוץ", "מבזיכי", "לבונה", "של", "לחם", "הפנים", "שמא", "יניחום", "ויפרוס", "הלחם:"]) ∧
    (flat b ↔ b ≠ .ordinary) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheFlatBaseForShowbreadFrankincense
