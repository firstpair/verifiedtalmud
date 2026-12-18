import VerifiedTalmud.Catalog
/-! 75a:16. Merit 2 righteous, 1 average, 0 wicked; distance 0 is the doorway. The average went out; the wicked roamed farther. -/
namespace Talmud.MannaByMerit
open Catalog

def words : List String := ["כתיב", "(במדבר", "יא,", "ט)", "וברדת", "הטל", "על", "המחנה", "לילה", "[ירד", "המן", "עליו]", "וכתיב", "(שמות", "טז,", "ד)", "ויצא", "העם", "ולקטו", "וכתיב", "(במדבר", "יא,", "ח)", "שטו", "העם", "ולקטו", "הא", "כיצד", "צדיקים", "ירד", "על", "פתח", "בתיהם", "בינונים", "יצאו", "ולקטו", "רשעים", "שטו", "ולקטו"]

abbrev distance2449 (merit : Nat) : Nat := 2 - merit

theorem textualCase  :
    ((words.drop 26).take 7 = ["הא", "כיצד", "צדיקים", "ירד", "על", "פתח", "בתיהם"]) ∧
    (distance2449 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 6 = ["בינונים", "יצאו", "ולקטו", "רשעים", "שטו", "ולקטו"]) ∧
    (distance2449 1 = 1 ∧ distance2449 0 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MannaByMerit
