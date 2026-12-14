import VerifiedTalmud.Catalog
/-! 46b:22–23. Number the four explanations in order of appearance. The numbering carries no ranking. Rabbi Yitzḥak Nappaḥa and Rabbi Yoḥanan add the third and fourth explanations. -/
namespace Talmud.WhatElishaSaw
open Catalog

def paragraph22 : List String := ["(מלכים", "ב", "ב,", "כד)", "ויפן", "אחריו", "ויראם", "ויקללם", "בשם", "ה'", "מה", "ראה", "אמר", "רב", "ראה", "ממש", "כדתניא", "רבן", "שמעון", "בן", "גמליאל", "אומר", "כל", "מקום", "שנתנו", "חכמים", "עיניהם", "או", "מיתה", "או", "עוני", "ושמואל", "אמר", "ראה", "שכולן", "נתעברה", "בהן", "אמן", "ביום", "הכיפורים"]
def paragraph23 : List String := ["ורבי", "יצחק", "נפחא", "אמר", "בלורית", "ראה", "להן", "כאמוריים", "ורבי", "יוחנן", "אמר", "ראה", "שלא", "היתה", "בהן", "לחלוחית", "של", "מצוה", "ודלמא", "בזרעייהו", "ניהוה", "הוה", "אמר", "רבי", "אלעזר", "לא", "בם", "ולא", "בזרעם", "עד", "סוף", "כל", "הדורות"]

def words : List String := paragraph22 ++ paragraph23
abbrev view (p : Person) : Nat := if p = «rav» then 1 else if p = «shmuel-(amora)» then 2 else if p = «rabbi-yitzhak-nappaha» then 3 else if p = «rabbi-yochanan-b-napacha» then 4 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 12).take 3 = ["אמר", "רב", "ראה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 31).take 2 = ["ושמואל", "אמר"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 41).take 2 = ["יצחק", "נפחא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 49).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 4 = ["אמר", "רב", "ראה", "ממש"] ∧
     (words.drop 31).take 9 = ["ושמואל", "אמר", "ראה", "שכולן", "נתעברה", "בהן", "אמן", "ביום", "הכיפורים"]) ∧
    (view «rav» ≠ view «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 18 = ["ורבי", "יצחק", "נפחא", "אמר", "בלורית", "ראה", "להן", "כאמוריים", "ורבי", "יוחנן", "אמר", "ראה", "שלא", "היתה", "בהן", "לחלוחית", "של", "מצוה"]) ∧
    (view «rabbi-yitzhak-nappaha» ≠ view «rabbi-yochanan-b-napacha» ∧ view «rabbi-yochanan-b-napacha» = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatElishaSaw
