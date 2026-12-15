import VerifiedTalmud.Catalog
/-! 7:4:2. The flag marks a city dweller. It concerns one who vows not to use “the house”: Rebbi Meir’s view fits the city dweller and not the villager. -/
namespace Talmud.MeirReasonableForTheCityDweller
open Catalog

def words : List String := ["הלכה:", "הַנּוֹדֵר", "מִן", "הַבַּיִת", "כול׳.", "נִרְאִין", "דִּבְרֵי", "רִבִּי", "מֵאִיר", "בְּעִירוֹנִי."]

abbrev meirReasonable (cityDweller : Bool) : Bool := cityDweller

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 2 = ["רִבִּי", "מֵאִיר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 5 = ["נִרְאִין", "דִּבְרֵי", "רִבִּי", "מֵאִיר", "בְּעִירוֹנִי."]) ∧
    (meirReasonable c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 4 = ["הַנּוֹדֵר", "מִן", "הַבַּיִת", "כול׳."]) ∧
    (meirReasonable true = true ∧ meirReasonable false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeirReasonableForTheCityDweller
