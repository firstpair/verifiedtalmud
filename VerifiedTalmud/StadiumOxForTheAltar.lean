import VerifiedTalmud.Catalog
/-! 40b:15–16. Rav: fit, since it was coerced. Shmuel: unfit, since a transgression was done with it, coerced or not. An animal that was worshipped is excluded from offerings of cattle. -/
namespace Talmud.StadiumOxForTheAltar
open Catalog

def paragraph15 : List String := ["רב", "אמר", "כשר", "ושמואל", "אמר", "פסול", "רב", "אמר", "כשר", "אנוס", "הוא", "ושמואל", "אמר", "פסול", "הרי", "נעבד", "בו", "עבירה"]
def paragraph16 : List String := ["מיתיבי", "(ויקרא", "א,", "ב)", "מן", "הבהמה", "להוציא", "את", "הרובע", "ואת", "הנרבע", "מן", "הבקר", "להוציא", "את", "הנעבד", "מן", "הצאן", "להוציא", "את", "המוקצה", "ומן", "הצאן", "להוציא", "את", "הנוגח"]

def words : List String := paragraph15 ++ paragraph16
abbrev fitForAltarRav (transgressionDone coerced : Bool) := !transgressionDone || coerced
abbrev fitForAltarShmuel (transgressionDone coerced : Bool) := !transgressionDone
abbrev excludedFromAltar (worshipped fromCattle : Bool) := worshipped && fromCattle

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 12 = ["רב", "אמר", "כשר", "אנוס", "הוא", "ושמואל", "אמר", "פסול", "הרי", "נעבד", "בו", "עבירה"]) ∧
    (fitForAltarRav true true = true ∧ fitForAltarShmuel true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 29).take 5 = ["מן", "הבקר", "להוציא", "את", "הנעבד"]) ∧
    (excludedFromAltar true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.StadiumOxForTheAltar
