import VerifiedTalmud.Catalog
/-! 33b:1. The first flag marks a new jar, the second wine. New jars may take wine. Old jars may take brine and fish stew, though not wine, ab initio. The baraita is taught by Rav Zevid bar Oshaya, who has no catalog entry. -/
namespace Talmud.NewJarsForWineOldForBrine
open Catalog

def words : List String := ["לכתחלה", "או", "דיעבד", "ת\"ש", "דתני", "רב", "זביד", "בר", "אושעיא", "הלוקח", "קנקנים", "מן", "העובדי", "כוכבים", "חדשים", "נותן", "לתוכן", "יין", "ישנים", "נותן", "לתוכן", "ציר", "ומורייס", "לכתחלה"]

abbrev mayFill (newJar wine : Bool) : Bool := newJar || !wine

theorem textualCase (w : Bool) :
    ((words.drop 14).take 4 = ["חדשים", "נותן", "לתוכן", "יין"]) ∧
    (mayFill true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 18).take 5 = ["ישנים", "נותן", "לתוכן", "ציר", "ומורייס"]) ∧
    (mayFill false false = true ∧ mayFill false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewJarsForWineOldForBrine
