import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38a:9. The family speaking here is the House of Garmu from 38a:7–8. Track only misuse through passing the skill to an unsuitable learner. Use the text’s concern that fine bread in the family might be taken as evidence of private use of showbread. Actual honesty alone does not eliminate suspicion. -/
namespace Talmud.TheBakersAndTheAppearanceOfBenefit
open Catalog

def words : List String := ["אמרו", "להם", "חכמים", "מה", "ראיתם", "שלא", "ללמד", "אמרו", "להם", "יודעין", "היו", "של", "בית", "אבא", "שבית", "זה", "עתיד", "ליחרב", "שמא", "ילמוד", "אדם", "שאינו", "מהוגן", "וילך", "ויעבוד", "עבודת", "כוכבים", "בכך", "ועל", "דבר", "זה", "מזכירין", "אותן", "לשבח", "מעולם", "לא", "נמצאת", "פת", "נקיה", "ביד", "בניהם", "שלא", "יאמרו", "ממעשה", "לחם", "הפנים", "זה", "ניזונין", "לקיים", "מה", "שנאמר", "(במדבר", "לב,", "כב)", "והייתם", "נקיים", "מה'", "ומישראל"]

abbrev concern1329 (taught misuse : Bool) := taught && misuse
abbrev clear1329 (honest suspicious : Bool) := honest && !suspicious

def inPassage (p : Person) : Bool :=
  if p = «house-of-garmu» then decide ((words.drop 11).take 3 = ["של", "בית", "אבא"]) else
  false

theorem textualCase (risk : Bool) :
    (inPassage «house-of-garmu» = true ∧
     (words.drop 3).take 4 = ["מה", "ראיתם", "שלא", "ללמד"] ∧
     (words.drop 18).take 5 = ["שמא", "ילמוד", "אדם", "שאינו", "מהוגן"]) ∧
    (concern1329 false risk = false ∧ concern1329 true risk = risk) := by
  refine ⟨by decide, ?_⟩
  cases risk <;> decide

theorem consequence (s : Bool) :
    (inPassage «house-of-garmu» = true ∧
     (words.drop 34).take 7 = ["מעולם", "לא", "נמצאת", "פת", "נקיה", "ביד", "בניהם"] ∧
     (words.drop 54).take 4 = ["והייתם", "נקיים", "מה'", "ומישראל"]) ∧
    (clear1329 true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheBakersAndTheAppearanceOfBenefit
