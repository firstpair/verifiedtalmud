import VerifiedTalmud.Catalog
/-! 88a:15–16. The first flag marks vestments that are soiled, the second dirt that water alone would remove. Soiled vestments are not laundered with natron or soap. Vestments only dirtied to the point that water would suffice are not soiled, and may be laundered with natron and soap. -/
namespace Talmud.SoiledPriestlyVestments
open Catalog

def paragraph15 : List String := ["ת\"ר", "בגדי", "כהונה", "אין", "עושין", "אותם", "מעשה", "מחט", "אלא", "מעשה", "אורג", "שנאמר", "(שמות", "כח,", "לב)", "מעשה", "אורג", "נתגעלו", "אין", "מכבסין", "לא", "בנתר", "ולא", "באהל"]
def paragraph16 : List String := ["הא", "במים", "מכבסין", "אמר", "אביי", "ה\"ק", "הוגעו", "במים", "מכבסין", "אותו", "בנתר", "ואהל"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayLaunderWithNatron (soiled onlyWaterNeeded : Bool) : Bool := !soiled || onlyWaterNeeded

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 27).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 7 = ["נתגעלו", "אין", "מכבסין", "לא", "בנתר", "ולא", "באהל"]) ∧
    (mayLaunderWithNatron true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 30).take 6 = ["הוגעו", "במים", "מכבסין", "אותו", "בנתר", "ואהל"]) ∧
    (mayLaunderWithNatron s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SoiledPriestlyVestments
