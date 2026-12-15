import VerifiedTalmud.Catalog
/-! 75a:14–15. The first flag says the offering is prepared in a vessel, the second that it is the two loaves or the shewbread. All vessel meal offerings are broken. Rav Pappa says it excludes the two loaves and the shewbread, which are not broken. -/
namespace Talmud.BreakingAllVesselMealOfferings
open Catalog

def paragraph14 : List String := ["מתני׳", "כל", "המנחות", "הנעשות", "בכלי", "טעונות", "פתיתה:"]
def paragraph15 : List String := ["גמ׳", "למעוטי", "מאי", "אמר", "רב", "פפא", "למעוטי", "שתי", "הלחם", "ולחם", "הפנים"]

def words : List String := paragraph14 ++ paragraph15
abbrev broken (inVessel loavesOrShewbread : Bool) : Bool := inVessel && !loavesOrShewbread

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 11).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 1).take 6 = ["כל", "המנחות", "הנעשות", "בכלי", "טעונות", "פתיתה:"]) ∧
    (broken true false = true ∧ broken false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 5 = ["למעוטי", "שתי", "הלחם", "ולחם", "הפנים"]) ∧
    (broken v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BreakingAllVesselMealOfferings
