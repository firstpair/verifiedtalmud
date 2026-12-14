import VerifiedTalmud.Catalog
/-! 60b:5–6. Act 1 is opening the eyes, blessed with “Who gives sight to the blind”; act 2 is dressing, blessed with “Who clothes the naked”. Each waking act has its own blessing. Formula 1 is “to don tefillin”, said for the arm; formula 2 is “concerning the mitzva of tefillin”, said for the head. The flag marks the head tefillin. -/
namespace Talmud.MorningBlessingsForTefillin
open Catalog

def paragraph5 : List String := ["כי", "שמע", "קול", "תרנגולא", "לימא", "ברוך", "אשר", "נתן", "לשכוי", "בינה", "להבחין", "בין", "יום", "ובין", "לילה", "כי", "פתח", "עיניה", "לימא", "ברוך", "פוקח", "עורים", "כי", "תריץ", "ויתיב", "לימא", "ברוך", "מתיר", "אסורים", "כי", "לביש", "לימא", "ברוך", "מלביש", "ערומים", "כי", "זקיף", "לימא", "ברוך", "זוקף", "כפופים", "כי", "נחית", "לארעא", "לימא", "ברוך", "רוקע", "הארץ", "על", "המים", "כי", "מסגי", "לימא", "ברוך", "המכין", "מצעדי", "גבר", "כי", "סיים", "מסאניה", "לימא", "ברוך", "שעשה", "לי", "כל", "צרכי", "כי", "אסר", "המייניה", "לימא", "ברוך", "אוזר", "ישראל", "בגבורה", "כי", "פריס", "סודרא", "על", "רישיה", "לימא", "ברוך", "עוטר", "ישראל", "בתפארה"]
def paragraph6 : List String := ["כי", "מעטף", "בציצית", "לימא", "ברוך", "אשר", "קדשנו", "במצותיו", "וצונו", "להתעטף", "בציצית", "כי", "מנח", "תפילין", "אדרעיה", "לימא", "ברוך", "אשר", "קדשנו", "במצותיו", "וצונו", "להניח", "תפילין", "ארישיה", "לימא", "ברוך", "אשר", "קדשנו", "במצותיו", "וצונו", "על", "מצות", "תפילין", "כי", "משי", "ידיה", "לימא", "ברוך", "אשר", "קדשנו", "במצותיו", "וצונו", "על", "נטילת", "ידים", "כי", "משי", "אפיה", "לימא", "ברוך", "המעביר", "חבלי", "שינה", "מעיני", "ותנומה", "מעפעפי", "ויהי", "רצון", "מלפניך", "ה'", "אלהי", "שתרגילני", "בתורתך", "ודבקני", "במצותיך", "ואל", "תביאני", "לא", "לידי", "חטא", "ולא", "לידי", "עון", "ולא", "לידי", "נסיון", "ולא", "לידי", "בזיון", "וכוף", "את", "יצרי", "להשתעבד", "לך", "ורחקני", "מאדם", "רע", "ומחבר", "רע", "ודבקני", "ביצר", "טוב", "ובחבר", "טוב", "בעולמך", "ותנני", "היום", "ובכל", "יום", "לחן", "ולחסד", "ולרחמים", "בעיניך", "ובעיני", "כל", "רואי", "ותגמלני", "חסדים", "טובים", "ברוך", "אתה", "ה'", "גומל", "חסדים", "טובים", "לעמו", "ישראל:"]

def words : List String := paragraph5 ++ paragraph6
abbrev morningBlessing (act : Nat) : Nat := if act = 1 then 1 else if act = 2 then 2 else 0
abbrev tefillinFormula (onHead : Bool) : Nat := if onHead then 2 else 1

theorem textualCase  :
    ((words.drop 15).take 7 = ["כי", "פתח", "עיניה", "לימא", "ברוך", "פוקח", "עורים"]) ∧
    (morningBlessing 1 = 1 ∧ morningBlessing 2 = 2 ∧ morningBlessing 1 ≠ morningBlessing 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 107).take 10 = ["ארישיה", "לימא", "ברוך", "אשר", "קדשנו", "במצותיו", "וצונו", "על", "מצות", "תפילין"]) ∧
    (tefillinFormula false = 1 ∧ tefillinFormula true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MorningBlessingsForTefillin
