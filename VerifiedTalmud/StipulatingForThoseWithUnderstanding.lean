import VerifiedTalmud.Catalog
/-! 93a:5–6. For himself, his adult children, adult slaves and his wife, who have understanding; not for minors or his animal. The flags mark an adult and an animal. The workers may not eat fourth-year fruit, but if he did not inform them he must redeem it and feed them. The flags mark fourth-year fruit and that he informed them. -/
namespace Talmud.StipulatingForThoseWithUnderstanding
open Catalog

def paragraph5 : List String := ["מתני׳", "קוצץ", "אדם", "על", "ידי", "עצמו", "על", "ידי", "בנו", "ובתו", "הגדולים", "על", "ידי", "עבדו", "ושפחתו", "הגדולים", "על", "ידי", "אשתו", "מפני", "שיש", "בהן", "דעת", "אבל", "אינו", "קוצץ", "על", "ידי", "בנו", "ובתו", "הקטנים", "ולא", "על", "ידי", "עבדו", "ושפחתו", "הקטנים", "ולא", "על", "ידי", "בהמתו", "מפני", "שאין", "בהן", "דעת"]
def paragraph6 : List String := ["השוכר", "את", "הפועלים", "לעשות", "בנטע", "רבעי", "שלו", "הרי", "אלו", "לא", "יאכלו", "אם", "לא", "הודיען", "פודה", "ומאכילן", "נתפרסו", "עגוליו", "נתפתחו", "חביותיו", "הרי", "אלו", "לא", "יאכלו", "אם", "לא", "הודיען", "מעשר", "ומאכילן"]

def words : List String := paragraph5 ++ paragraph6
abbrev canStipulate (adult isAnimal : Bool) : Bool := adult && !isAnimal
abbrev mustRedeem (fourthYear informed : Bool) : Bool := fourthYear && !informed

theorem textualCase (a : Bool) :
    ((words.drop 19).take 4 = ["מפני", "שיש", "בהן", "דעת"]) ∧
    (canStipulate a false = a ∧ canStipulate a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (i : Bool) :
    ((words.drop 56).take 5 = ["אם", "לא", "הודיען", "פודה", "ומאכילן"]) ∧
    (mustRedeem true i = !i ∧ mustRedeem false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.StipulatingForThoseWithUnderstanding
