import VerifiedTalmud.Catalog
/-! 77b:15–16. Use Rava’s premise that the pair in the theft verse cannot produce the hybrid whereas the sheep and goat pair can. Test any constant proposed inclusion value against both contexts. -/
namespace Talmud.ContextOfOrAndHybridAnimals
open Catalog

def paragraph15 : List String := ["וכל", "או", "לרבות", "הוא", "והתניא", "(ויקרא", "כב,", "כז)", "שור", "או", "כשב", "פרט", "לכלאים", "או", "עז", "פרט", "לנדמה"]
def paragraph16 : List String := ["אמר", "רבא", "הכא", "מענייניה", "דקרא", "והכא", "מענייניה", "דקרא", "הכא", "גבי", "גניבה", "דכתיב", "שור", "או", "שה", "שאי", "אתה", "יכול", "להוציא", "כלאים", "מביניהם", "או", "לרבות", "כלאים", "גבי", "קדשים", "דכתיב", "כשב", "ועז", "שאתה", "יכול", "להוציא", "כלאים", "מביניהם", "או", "למעט", "הוא"]

def words : List String := paragraph15 ++ paragraph16
abbrev includesHybrid (possiblePair : Bool) := !possiblePair

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 18).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["וכל", "או", "לרבות", "הוא"] ∧
     (words.drop 17).take 8 = ["אמר", "רבא", "הכא", "מענייניה", "דקרא", "והכא", "מענייניה", "דקרא"] ∧
     (words.drop 38).take 3 = ["או", "לרבות", "כלאים"] ∧
     (words.drop 51).take 3 = ["או", "למעט", "הוא"]) ∧
    (includesHybrid false = true ∧ includesHybrid true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 32).take 6 = ["שאי", "אתה", "יכול", "להוציא", "כלאים", "מביניהם"] ∧
     (words.drop 46).take 8 = ["שאתה", "יכול", "להוציא", "כלאים", "מביניהם", "או", "למעט", "הוא"]) ∧
    (¬ (includesHybrid true = c ∧ includesHybrid false = c)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ContextOfOrAndHybridAnimals
