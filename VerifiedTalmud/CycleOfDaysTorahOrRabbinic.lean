import VerifiedTalmud.Catalog
/-! 15b:2–3. The first view holds that the expected periods are a Torah matter, so a woman with a cycle of days is forbidden at that time. The first flag marks the Torah view, the second a cycle of days. Rabba bar bar Ḥana permits her even with a cycle of days, because he holds the expected periods are rabbinic. The model feeds his rabbinic view into the rule. -/
namespace Talmud.CycleOfDaysTorahOrRabbinic
open Catalog

def paragraph2 : List String := ["קסבר", "וסתות", "דאורייתא"]
def paragraph3 : List String := ["רבה", "בר", "בר", "חנה", "אמר", "אפילו", "יש", "לה", "וסת", "לימים", "מותרת", "קסבר", "וסתות", "דרבנן"]

def words : List String := paragraph2 ++ paragraph3
abbrev allowed (torahLaw cycleOfDays : Bool) : Bool := !(torahLaw && cycleOfDays)
abbrev holdsRabbinic (p : Person) : Bool := decide (p = «rabbah-bar-bar-chanah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 3).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 0).take 3 = ["קסבר", "וסתות", "דאורייתא"]) ∧
    (allowed true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 3).take 14 = ["רבה", "בר", "בר", "חנה", "אמר", "אפילו", "יש", "לה", "וסת", "לימים", "מותרת", "קסבר", "וסתות", "דרבנן"]) ∧
    (allowed (!holdsRabbinic «rabbah-bar-bar-chanah») c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CycleOfDaysTorahOrRabbinic
