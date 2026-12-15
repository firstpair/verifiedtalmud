import VerifiedTalmud.Catalog
/-! 1:1:13–14. The first flag marks a lame person, the second a sick one. The verse speaks of “walking occasions”, so the lame is exempt. The verse says “you shall enjoy”, which the sick cannot, so he too is exempt. -/
namespace Talmud.LameAndSickExemptFromAppearing
open Catalog

def paragraph13 : List String := ["חִיגֵּר.", "דִּכְתִיב", "רְגָלִים."]
def paragraph14 : List String := ["חוֹלֶה.", "דִּכְתִיב", "וְשָׂמַחְתָּ."]

def words : List String := paragraph13 ++ paragraph14
abbrev exemptFromPilgrimage (lame sick : Bool) : Bool := lame || sick

theorem textualCase (s : Bool) :
    ((words.drop 0).take 3 = ["חִיגֵּר.", "דִּכְתִיב", "רְגָלִים."]) ∧
    (exemptFromPilgrimage true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    ((words.drop 3).take 3 = ["חוֹלֶה.", "דִּכְתִיב", "וְשָׂמַחְתָּ."]) ∧
    (exemptFromPilgrimage l true = true ∧ exemptFromPilgrimage false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LameAndSickExemptFromAppearing
