import VerifiedTalmud.Catalog
/-! 4b:11. The first flag marks blood from two corpses, the second Rabbi Akiva’s view. He reads the plural “bodies” as two, so a combined quarter-log defiles; from one corpse it defiles on both views. The flags are as above. The Rabbis read the plural as bodies in general, so blood combined from two corpses does not defile. -/
namespace Talmud.BloodFromTwoCorpses
open Catalog

def words : List String := ["ור\"ע", "ורבנן", "בהא", "פליגי", "ר\"ע", "סבר", "(ויקרא", "כא,", "יא)", "נפשות", "תרתי", "משמע", "ורבנן", "סברי", "נפשות", "דעלמא", "משמע"]

abbrev impureByQuarterLog (fromTwoCorpses followsAkiva : Bool) : Bool := !fromTwoCorpses || followsAkiva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 4).take 2 = ["ר\"ע", "סבר"]) else
  false

theorem textualCase (t a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 4 = ["נפשות", "תרתי", "משמע", "ורבנן"]) ∧
    (impureByQuarterLog t true = true ∧ impureByQuarterLog false a = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 5 = ["ורבנן", "סברי", "נפשות", "דעלמא", "משמע"]) ∧
    (impureByQuarterLog t false = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BloodFromTwoCorpses
