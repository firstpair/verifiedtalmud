import VerifiedTalmud.Catalog
/-! 28b:2. Rabbi Yoḥanan explains that the early generations, who had no pepper, used them. The first flag is having pepper; the second a roast to season. They crushed them and dipped roasted meat in them; with pepper at hand the seeds were not needed for this. -/
namespace Talmud.ArugulaSeedsBeforePepper
open Catalog

def words : List String := ["זרע", "גרגיר", "למאי", "חזי", "א\"ר", "יוחנן", "שכן", "ראשונים", "שלא", "היה", "להן", "פלפלין", "שוחקין", "אותו", "ומטבילין", "בו", "את", "הצלי"]

abbrev useSeeds (hadPepper roast : Bool) := !hadPepper && roast

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 6 = ["שכן", "ראשונים", "שלא", "היה", "להן", "פלפלין"]) ∧
    (useSeeds false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 6 = ["שוחקין", "אותו", "ומטבילין", "בו", "את", "הצלי"]) ∧
    (useSeeds true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ArugulaSeedsBeforePepper
