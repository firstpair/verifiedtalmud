import VerifiedTalmud.Catalog
/-! 10:3:10. Honey grows in the hive, bread is not a product of the oven; the flags mark growth within the vessel and honey. Rebbi Eliezer (רבי ליעזר, the Jerusalem spelling of Eliezer), the Tanna Rabbi Eliezer ben Hyrcanus; anyone the model marks as disputing is he. -/
namespace Talmud.HoneyFromTheHiveBreadNotFromTheOven
open Catalog

def words : List String := ["אַף", "בְּפַת", "כֵּן", "מַחְלוֹקֶת", "רִבִּי", "לִיעֶזֶר", "וַחֲכָמִים.", "דְּבַשׁ", "גִּידּוּלֵי", "כַּוֶורֶת.", "פַּת", "אֵינָהּ", "גִידּוּלֵי", "תַנּוּר."]

abbrev productOf (grownInVessel : Bool) (honey : Bool) : Bool := grownInVessel && honey
abbrev disputed (p : Person) : Bool := decide (p = «rabbi-eliezer-b-hyrcanus»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 7 = ["דְּבַשׁ", "גִּידּוּלֵי", "כַּוֶורֶת.", "פַּת", "אֵינָהּ", "גִידּוּלֵי", "תַנּוּר."]) ∧
    (productOf true true = true ∧ productOf false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 4 = ["מַחְלוֹקֶת", "רִבִּי", "לִיעֶזֶר", "וַחֲכָמִים."]) ∧
    (∀ p : Person, disputed p = true → p = «rabbi-eliezer-b-hyrcanus») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.HoneyFromTheHiveBreadNotFromTheOven
