import VerifiedTalmud.Catalog
/-! 38a:1. First flag: Rav Taḥlifa fell silent; second: Rav Ḥisda supplied a reply. The difficulty is resolved only when the silence is followed by Rav Ḥisda’s answer. The measure counts the drill’s hole together with its thick stopper portion, so it is at least the hole alone and equals it only when the stopper adds nothing. -/
namespace Talmud.RavHisdaOnTheDrillAndItsPlug
open Catalog

def words : List String := ["כמלא", "נקב", "של", "עול", "אישתיק", "וא\"ל", "רב", "חסדא", "שמא", "מקדח", "וחיסומו", "שנינו"]

abbrev answered (silent hisdaReplies : Bool) : Bool := silent && hisdaReplies
abbrev measure (drill plug : Nat) : Nat := drill + plug

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["כמלא", "נקב", "של", "עול", "אישתיק"]) ∧
    (answered true true = true ∧ answered s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d p : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 4 = ["שמא", "מקדח", "וחיסומו", "שנינו"]) ∧
    (measure d p ≥ d ∧ measure d 0 = d) := by
  refine ⟨by decide, ?_⟩
  unfold measure
  omega

end Talmud.RavHisdaOnTheDrillAndItsPlug
