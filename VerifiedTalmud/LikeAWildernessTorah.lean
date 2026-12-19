import VerifiedTalmud.Catalog
/-! 55a:9. Gift. Given as gift. -/
namespace Talmud.LikeAWildernessTorah
open Catalog

def words : List String := ["א\"ל", "כיון", "שעושה", "אדם", "את", "עצמו", "כמדבר", "שהוא", "מופקר", "לכל", "תורה", "ניתנה", "לו", "במתנה", "שנאמר", "וממדבר", "מתנה", "וכיון", "שניתנה", "לו", "במתנה", "נחלו", "אל", "שנאמר", "וממתנה", "נחליאל", "וכיון", "שנחלו", "אל", "עולה", "לגדולה", "שנאמר", "ומנחליאל", "במות", "ואם", "הגביה", "עצמו", "הקב\"ה", "משפילו", "שנאמר", "(במדבר", "כא,", "כ)", "ומבמות", "הגיא", "ולא", "עוד", "אלא", "ששוקעין", "אותו", "בקרקע", "שנאמר", "(במדבר", "כא,", "כ)", "ונשקפה", "על", "פני", "הישימון", "ואם", "חוזר", "בו", "הקב\"ה", "מגביהו"]

abbrev gift4954 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 9 = ["כיון", "שעושה", "אדם", "את", "עצמו", "כמדבר", "שהוא", "מופקר", "לכל"]) ∧
    (gift4954 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["תורה", "ניתנה", "לו", "במתנה"]) ∧
    (gift4954 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeAWildernessTorah
