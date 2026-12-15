import VerifiedTalmud.Catalog
/-! 134b:1. One may wash the baby before and after the circumcision and sprinkle water on him by hand but not with a vessel. The flags mark the hand and a vessel. Rabbi Elazar ben Azarya: one may wash the baby on the third day that falls on Shabbat, from “on the third day when they were in pain”. The flag marks Shabbat. -/
namespace Talmud.WashingTheBabyOnTheThirdDay
open Catalog

def words : List String := ["מתני׳", "מרחיצין", "את", "הקטן", "בין", "לפני", "המילה", "ובין", "לאחר", "המילה", "ומזלפין", "עליו", "ביד", "אבל", "לא", "בכלי", "ר\"א", "בן", "עזריה", "אומר", "מרחיצין", "את", "הקטן", "ביום", "השלישי", "שחל", "להיות", "בשבת", "שנאמר", "(בראשית", "לד,", "כה)", "ויהי", "ביום", "השלישי", "בהיותם", "כואבים"]

abbrev sprinkle (byHand vessel : Bool) : Bool := byHand && !vessel
abbrev washThirdDay (p : Person) (shabbat : Bool) : Bool := decide (p = «rabbi-elazar-b-azaryah») || !shabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 16).take 3 = ["ר\"א", "בן", "עזריה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 10).take 6 = ["ומזלפין", "עליו", "ביד", "אבל", "לא", "בכלי"]) ∧
    (sprinkle true v = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 16).take 12 = ["ר\"א", "בן", "עזריה", "אומר", "מרחיצין", "את", "הקטן", "ביום", "השלישי", "שחל", "להיות", "בשבת"]) ∧
    (washThirdDay «rabbi-elazar-b-azaryah» s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WashingTheBabyOnTheThirdDay
