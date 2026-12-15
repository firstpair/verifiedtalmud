import VerifiedTalmud.Catalog
/-! 21b:12–14. The first flag marks Beit Hillel’s view (otherwise Beit Shammai’s), the second that the water is also fit to drink. Beit Shammai permit heating only water fit for drinking; Beit Hillel permit it. The first flag marks Beit Hillel’s view, the second that the fire warms the whole body (as a bonfire does). The baraita shows that Beit Shammai forbid even a bonfire for warming, so the mishna’s permission is Beit Hillel’s alone, and Beit Shammai do not distinguish between benefit to the whole body and to one limb. -/
namespace Talmud.FireForWarmingByBeitHillel
open Catalog

def paragraph12 : List String := ["מתני׳", "ב\"ש", "אומרים", "לא", "יחם", "אדם", "חמין", "לרגליו", "אלא", "אם", "כן", "ראויין", "לשתיה", "וב\"ה", "מתירין", "עושה", "אדם", "מדורה", "ומתחמם", "כנגדה:"]
def paragraph13 : List String := ["גמ׳", "איבעיא", "להו", "האי", "מדורה", "מאן", "קתני", "לה", "דברי", "הכל", "היא", "ושני", "להו", "לבית", "שמאי", "בין", "הנאת", "כל", "גופו", "להנאת", "אבר", "אחד", "או", "דלמא", "ב\"ה", "קתני", "לה", "אבל", "ב\"ש", "לא", "שני", "להו"]
def paragraph14 : List String := ["ת\"ש", "ב\"ש", "אומרים", "לא", "יעשה", "אדם", "מדורה", "ויתחמם", "כנגדה", "וב\"ה", "מתירין:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev mayHeatWater (hillel fitToDrink : Bool) := hillel || fitToDrink
abbrev mayMakeFire (hillel wholeBody : Bool) := hillel && wholeBody

theorem textualCase (f : Bool) :
    ((words.drop 3).take 10 = ["לא", "יחם", "אדם", "חמין", "לרגליו", "אלא", "אם", "כן", "ראויין", "לשתיה"]) ∧
    (mayHeatWater false false = false ∧ mayHeatWater false true = true ∧ mayHeatWater true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (w : Bool) :
    ((words.drop 55).take 8 = ["לא", "יעשה", "אדם", "מדורה", "ויתחמם", "כנגדה", "וב\"ה", "מתירין:"]) ∧
    (mayMakeFire false w = false ∧ mayMakeFire true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FireForWarmingByBeitHillel
