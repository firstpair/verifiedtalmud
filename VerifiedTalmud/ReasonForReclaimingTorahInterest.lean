import VerifiedTalmud.Catalog
/-! 61b:19. The flags mark that the interest is forbidden by Torah law and that a verse supports reclaiming it. Rav Naḥman bar Yitzḥak, written אר״נ, and Rabbi Elazar, written ר״א, are left unnamed because both appear only as abbreviations. Same flags. The reasoning reaches only interest forbidden by Torah law. -/
namespace Talmud.ReasonForReclaimingTorahInterest
open Catalog

def words : List String := ["אר\"נ", "בר", "יצחק", "מ\"ט", "דר\"א", "דאמר", "קרא"]

abbrev reclaimable (torahInterest verseSupport : Bool) : Bool := torahInterest && verseSupport

theorem textualCase (t v : Bool) :
    ((words.drop 5).take 2 = ["דאמר", "קרא"]) ∧
    (reclaimable t v = true → v = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases v <;> decide

theorem consequence (t v : Bool) :
    ((words.drop 1).take 2 = ["בר", "יצחק"]) ∧
    (reclaimable t v = true → t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases v <;> decide

end Talmud.ReasonForReclaimingTorahInterest
