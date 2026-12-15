import VerifiedTalmud.Catalog
/-! 28a:14. The first flag marks recitation before noon, the second within the day. The mishna allows it all day. The first flag marks one who postpones it excessively, the second that he still prays within the day. He fulfils the obligation but is called negligent. Plain Rabbi Yoḥanan is rabbi-yochanan-b-napacha. -/
namespace Talmud.AdditionalPrayerAllDayButNegligent
open Catalog

def words : List String := ["ושל", "מוספין", "כל", "היום:", "א\"ר", "יוחנן", "ונקרא", "פושע"]

abbrev validMusaf (beforeNoon withinDay : Bool) : Bool := beforeNoon || withinDay
abbrev negligent (postponed withinDay : Bool) : Bool := postponed && withinDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["ושל", "מוספין", "כל", "היום:"]) ∧
    (validMusaf b true = true ∧ validMusaf false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 2 = ["ונקרא", "פושע"]) ∧
    (negligent true w = w ∧ negligent false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AdditionalPrayerAllDayButNegligent
