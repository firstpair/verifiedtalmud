import VerifiedTalmud.Catalog
/-! 94a:5. The first tanna of the mishna holds him liable. The first flag marks Rabbi Shimon’s view, the second labor needed for its own sake; the first tanna does not require it. Rabba bar bar Ḥana in the name of Rabbi Yoḥanan, and (by the English, Rav Yosef) in the name of Rabbi Shimon ben Lakish, report that Rabbi Shimon (ר"ש, taken to be Rabbi Shimon bar Yoḥai) would exempt, because removing a corpse is labor not needed for its own sake. The second tradent’s name is abbreviated and left unnamed here. -/
namespace Talmud.CorpseOnTheBedAndRabbiShimon
open Catalog

def words : List String := ["את", "המת", "במטה", "חייב", "וכן", "כזית", "מן", "המת", "וכו':", "אמר", "רבה", "בב\"ח", "א\"ר", "יוחנן", "וא\"ר", "יוסף", "אמר", "רשב\"ל", "פוטר", "היה", "ר\"ש"]

abbrev liableCarrying (shimon needsItself : Bool) : Bool := !shimon || needsItself
abbrev viewOf (p : Person) : Bool := decide (p = «shimon-bar-yochai»)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 10).take 2 = ["רבה", "בב\"ח"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 1 = ["רשב\"ל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 20).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["את", "המת", "במטה", "חייב"]) ∧
    (liableCarrying false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 2 = ["פוטר", "היה"]) ∧
    (liableCarrying (viewOf «shimon-bar-yochai») false = false ∧ liableCarrying (viewOf «shimon-bar-yochai») true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.CorpseOnTheBedAndRabbiShimon
