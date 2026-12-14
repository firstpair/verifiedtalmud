import VerifiedTalmud.Catalog
/-! 8:1:12–13. The first flag marks the honey of former times, the second the amount stated in the mishna. For present honey the measure is enough to cook a light egg. The first flag marks a small limb, the second a child one day old. -/
namespace Talmud.HoneyAndOilMeasures
open Catalog

def paragraph12 : List String := ["דְּבַשׁ.", "הָדָא", "דְאַתְּ", "אָמַר.", "בָּהֵין", "עָתִיקֵי.", "בְּרַם", "בָּהֵן", "דִּידָן", "כְּדֵי", "לְבַשֵּׁל", "בֵּיצָה", "קַלָּה."]
def paragraph13 : List String := ["שֶׁמֶן", "כְּדֵי", "לָסוּךְ", "אֵבֶר", "קָטָן.", "וּבִלְבַד", "אֶבָר", "קָטָן", "שֶׁל", "קָטָן", "בֶּן", "יוֹמוֹ."]

def words : List String := paragraph12 ++ paragraph13
abbrev mishnahMeasureApplies (oldHoney enough : Bool) := oldHoney && enough
abbrev oilMeasureMet (smallLimb newborn : Bool) := smallLimb && newborn

theorem textualCase (e : Bool) :
    ((words.drop 6).take 7 = ["בְּרַם", "בָּהֵן", "דִּידָן", "כְּדֵי", "לְבַשֵּׁל", "בֵּיצָה", "קַלָּה."]) ∧
    (mishnahMeasureApplies false e = false ∧ (mishnahMeasureApplies true e = true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (l n : Bool) :
    ((words.drop 18).take 7 = ["וּבִלְבַד", "אֶבָר", "קָטָן", "שֶׁל", "קָטָן", "בֶּן", "יוֹמוֹ."]) ∧
    (oilMeasureMet l n = true ↔ (l = true ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases n <;> decide

end Talmud.HoneyAndOilMeasures
