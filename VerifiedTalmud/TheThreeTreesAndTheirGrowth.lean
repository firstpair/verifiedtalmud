import VerifiedTalmud.Catalog
/-! 48a:1. The two entries mark prohibited original material and prohibited new growth. Initial dedication covers both. Compare intentional trimming followed by regrowth with the case of a separate object already removed. The original tree is permitted in both, while dedicated regrowth must be removed. -/
namespace Talmud.TheThreeTreesAndTheirGrowth
open Catalog

def words : List String := ["מתני׳", "שלש", "אשרות", "הן", "אילן", "שנטעו", "מתחלה", "לשם", "עבודת", "כוכבים", "הרי", "זו", "אסורה", "גידעו", "ופיסלו", "לשם", "עבודת", "כוכבים", "והחליף", "נוטל", "מה", "שהחליף", "העמיד", "תחתיה", "עבודת", "כוכבים", "ונטלה", "הרי", "זו", "מותרת:"]

abbrev tree470 (initial trimmed : Bool) := (initial, initial || trimmed)

theorem textualCase (t : Bool) :
    ((words.drop 4).take 9 = ["אילן", "שנטעו", "מתחלה", "לשם", "עבודת", "כוכבים", "הרי", "זו", "אסורה"]) ∧
    (tree470 true t = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 13).take 9 = ["גידעו", "ופיסלו", "לשם", "עבודת", "כוכבים", "והחליף", "נוטל", "מה", "שהחליף"] ∧
     (words.drop 22).take 8 = ["העמיד", "תחתיה", "עבודת", "כוכבים", "ונטלה", "הרי", "זו", "מותרת:"]) ∧
    (tree470 false t = (false,t)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheThreeTreesAndTheirGrowth
