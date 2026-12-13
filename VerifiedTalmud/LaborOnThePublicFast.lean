import VerifiedTalmud.Catalog
/-! 12b:12. Rav Ḥisda transmits Rav Yirmeya bar Abba’s comparison of the fast with a solemn assembly. Extending the pleasure-based explanation to cover work changes the test exactly for work that gives no pleasure. In the comparison of these two grounds, the assembly analogy covers labor regardless of enjoyment and leaves the already covered pleasures within the restriction. -/
namespace Talmud.LaborOnThePublicFast
open Catalog

def words : List String := ["גמ׳", "בשלמא", "כולהו", "אית", "בהו", "תענוג", "רחיצה", "וסיכה", "ותשמיש", "המטה", "אבל", "מלאכה", "צער", "הוא", "אמר", "רב", "חסדא", "אמר", "רב", "ירמיה", "בר", "אבא", "אמר", "קרא", "(יואל", "א,", "יד)", "קדשו", "צום", "קראו", "עצרה", "אספו", "זקנים", "כעצרת", "מה", "עצרת", "אסור", "בעשיית", "מלאכה", "אף", "תענית", "אסור", "בעשיית", "מלאכה"]

def covered (pleasure work : Bool) := pleasure || work

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 15).take 2 = ["רב", "חסדא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 18).take 4 = ["רב", "ירמיה", "בר", "אבא"]) else
  false

theorem textualCase (p w : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 10).take 4 = ["אבל", "מלאכה", "צער", "הוא"] ∧
     (words.drop 34).take 10 = ["מה", "עצרת", "אסור", "בעשיית", "מלאכה", "אף", "תענית", "אסור", "בעשיית", "מלאכה"]) ∧
    (covered p w ≠ p ↔ w = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 2).take 4 = ["כולהו", "אית", "בהו", "תענוג"] ∧
     (words.drop 27).take 6 = ["קדשו", "צום", "קראו", "עצרה", "אספו", "זקנים"]) ∧
    (covered x true = true ∧ covered true x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.LaborOnThePublicFast
