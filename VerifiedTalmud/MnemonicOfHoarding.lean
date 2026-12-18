import VerifiedTalmud.Catalog
/-! 90b:3. Hoarding produce, then the prohibitions. Seven. -/
namespace Talmud.MnemonicOfHoarding
open Catalog

def words : List String := ["(סימן", "אוצרי", "פירות", "אין", "אוצרין", "ואין", "מוציאין", "ואין", "משתכרין", "פעמים", "בביצים", "מתריעין", "ולא", "מוציאין)"]

abbrev topics2487 : List String := ["hoarders","no hoarding","no export","no profit twice","eggs","alarm","no leaving"]

theorem textualCase  :
    ((words.drop 0).take 7 = ["(סימן", "אוצרי", "פירות", "אין", "אוצרין", "ואין", "מוציאין"]) ∧
    (topics2487.take 3 = ["hoarders","no hoarding","no export"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 7 = ["ואין", "משתכרין", "פעמים", "בביצים", "מתריעין", "ולא", "מוציאין)"]) ∧
    (topics2487.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MnemonicOfHoarding
