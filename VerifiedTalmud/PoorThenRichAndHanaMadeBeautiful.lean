import VerifiedTalmud.Catalog
/-! 23b:12–13. The first flag marks that they were made poor; the second marks Rabbi Mani’s complaint that they now press him for support. Rabbi Mani is left unnamed, since the catalog has two Rabbi Mana entries. The first flag marks that she was made beautiful; the second that she then domineered over her husband. -/
namespace Talmud.PoorThenRichAndHanaMadeBeautiful
open Catalog

def paragraph12 : List String := ["ותו", "רבי", "מני", "הוה", "שכיח", "קמיה", "דרבי", "יצחק", "בן", "אלישיב", "אמר", "ליה", "עתירי", "דבי", "חמי", "קא", "מצערו", "לי", "אמר", "ליענו", "ואיענו", "אמר", "קא", "דחקו", "לי", "אמר", "ליעתרו", "ואיעתרו"]
def paragraph13 : List String := ["אמר", "לא", "מיקבלי", "עלי", "אינשי", "ביתי", "א\"ל", "מה", "שמה", "חנה", "תתייפי", "חנה", "ונתייפת", "אמר", "ליה", "קא", "מגנדרא", "עלי", "א\"ל", "אי", "הכי", "תחזור", "חנה", "לשחרוריתה", "וחזרה", "חנה", "לשחרוריתה"]

def words : List String := paragraph12 ++ paragraph13
abbrev madeRichAgain (madePoor pressedForSupport : Bool) := madePoor && pressedForSupport
abbrev beautyRevoked (madeBeautiful domineering : Bool) := madeBeautiful && domineering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-elyashiv» then decide ((words.drop 6).take 4 = ["דרבי", "יצחק", "בן", "אלישיב"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yitzhak-b-elyashiv» = true ∧
     (words.drop 25).take 3 = ["אמר", "ליעתרו", "ואיעתרו"]) ∧
    (madeRichAgain true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yitzhak-b-elyashiv» = true ∧
     (words.drop 49).take 6 = ["תחזור", "חנה", "לשחרוריתה", "וחזרה", "חנה", "לשחרוריתה"]) ∧
    (beautyRevoked true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PoorThenRichAndHanaMadeBeautiful
