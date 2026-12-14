import VerifiedTalmud.Catalog
/-! 17b:4–5. Were the Torah Hebrew-only (first flag), the verse would be needed only because “hear” might suggest any language, the second flag. It was needed: one might have read “hear” as the Rabbis do, so the Torah wrote “and they shall be”; with that reading present, the verse is needed either way. -/
namespace Talmud.WhyVehayuIsWrittenForShema
open Catalog

def paragraph4 : List String := ["לימא", "קסבר", "רבי", "כל", "התורה", "כולה", "בכל", "לשון", "נאמרה", "דאי", "סלקא", "דעתך", "בלשון", "הקודש", "נאמרה", "למה", "לי", "למכתב", "והיו"]
def paragraph5 : List String := ["אצטריך", "סלקא", "דעתך", "שמע", "כרבנן", "כתב", "רחמנא", "והיו"]

def words : List String := paragraph4 ++ paragraph5
abbrev vehayuNeeded (torahHebrewOnly shemaSuggestsAny : Bool) := !torahHebrewOnly || shemaSuggestsAny

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 3 = ["קסבר", "רבי", "כל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 15).take 4 = ["למה", "לי", "למכתב", "והיו"]) ∧
    (vehayuNeeded true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 22).take 5 = ["שמע", "כרבנן", "כתב", "רחמנא", "והיו"]) ∧
    (vehayuNeeded h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WhyVehayuIsWrittenForShema
