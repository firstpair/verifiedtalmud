import VerifiedTalmud.Catalog
/-! 25a:4–6. The first flag says the source, second tithe, is lenient, the second that the target is stringent. If impure second tithe may not be burned, how much more consecrated food. Consecrated food has six stringencies: piggul, notar, an offering, misuse, karet and the prohibition to an onen. -/
namespace Talmud.ConsecratedAndTerumaFromIt
open Catalog

def paragraph4 : List String := ["לאו", "קל", "וחומר", "הוא", "מה", "מעשר", "הקל", "אמרה", "תורה", "לא", "בערתי", "ממנו", "בטמא", "קדש", "חמור", "לא", "כ\"ש"]
def paragraph5 : List String := ["א\"ה", "תרומה", "נמי", "לימא", "ק\"ו", "הוא", "הא", "כתיב", "ממנו"]
def paragraph6 : List String := ["ומה", "ראית", "מסתברא", "קדש", "לא", "ממעיטנא", "שכן", "סימן", "פנ\"ק", "עכ\"ס", "פיגול", "נותר", "קרבן", "מעילה", "וכרת", "אסור", "לאונן"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev aFortiori (sourceLenient targetStringent : Bool) : Bool := sourceLenient && targetStringent
abbrev holyStringencies : List String := ["piggul", "notar", "korban", "meilah", "karet", "onen"]

theorem textualCase (t : Bool) :
    ((words.drop 4).take 3 = ["מה", "מעשר", "הקל"]) ∧
    (aFortiori true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 36).take 7 = ["פיגול", "נותר", "קרבן", "מעילה", "וכרת", "אסור", "לאונן"]) ∧
    (holyStringencies.length = 6) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.ConsecratedAndTerumaFromIt
