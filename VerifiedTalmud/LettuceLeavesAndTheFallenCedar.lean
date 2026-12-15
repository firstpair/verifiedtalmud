import VerifiedTalmud.Catalog
/-! 57b:4. Sixty myriads, each myriad ten thousand; the testimony is Rabbi Yishmael ben Satriel’s (named in the English but not in this paragraph’s Hebrew). Sixteen wagons passed abreast on its trunk. -/
namespace Talmud.LettuceLeavesAndTheFallenCedar
open Catalog

def words : List String := ["חזירין", "שבמקומנו", "יש", "להם", "ששים", "רבוא", "קלפים", "בבית", "המסס", "שלו", "פעם", "אחת", "נפל", "ארז", "אחד", "שבמקומנו", "ועברו", "שש", "עשרה", "קרונות", "על", "חודו", "אחת"]

abbrev leaves : Nat := 600000
abbrev wagonsAbreast : Nat := 16

theorem textualCase (k : Nat) :
    ((words.drop 2).take 5 = ["יש", "להם", "ששים", "רבוא", "קלפים"]) ∧
    (k = 60 → leaves = k * 10000) := by
  refine ⟨by decide, ?_⟩
  unfold leaves
  omega

theorem consequence (w : Nat) :
    ((words.drop 16).take 6 = ["ועברו", "שש", "עשרה", "קרונות", "על", "חודו"]) ∧
    (w = 16 → wagonsAbreast = w ∧ wagonsAbreast > 15) := by
  refine ⟨by decide, ?_⟩
  unfold wagonsAbreast
  omega

end Talmud.LettuceLeavesAndTheFallenCedar
