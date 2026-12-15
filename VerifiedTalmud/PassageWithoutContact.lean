import VerifiedTalmud.Catalog
/-! 70a:17–18. Compare counting only the animal’s own offspring with counting another’s as well. Preserve the explicit unresolved conclusion. Rav Aha distinguishes passage through the space from touching the walls. Test both proposed criteria without selecting a ruling. -/
namespace Talmud.PassageWithoutContact
open Catalog

def paragraph17 : List String := ["הדביק", "שני", "רחמים", "ויצא", "מזה", "ונכנס", "לזה", "מהו", "דידיה", "פטר", "דלאו", "דידיה", "לא", "פטר", "או", "דלמא", "דלאו", "דידיה", "נמי", "פטר", "תיקו"]
def paragraph18 : List String := ["בעי", "רב", "אחא", "נפתחו", "כותלי", "בית", "הרחם", "מהו", "אויר", "רחם", "מקדיש", "והאיכא", "או", "דלמא", "נגיעת", "רחם", "מקדשה", "והא", "ליכא"]

def words : List String := paragraph17 ++ paragraph18
abbrev countsFor (otherAllowed own : Bool) := own || otherAllowed
abbrev consecrates (byContact passes touches : Bool) := if byContact then touches else passes

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 21).take 3 = ["בעי", "רב", "אחא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 8).take 6 = ["דידיה", "פטר", "דלאו", "דידיה", "לא", "פטר"] ∧
     (words.drop 14).take 7 = ["או", "דלמא", "דלאו", "דידיה", "נמי", "פטר", "תיקו"]) ∧
    (countsFor false o ≠ countsFor true o ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 24).take 5 = ["נפתחו", "כותלי", "בית", "הרחם", "מהו"] ∧
     (words.drop 29).take 4 = ["אויר", "רחם", "מקדיש", "והאיכא"] ∧
     (words.drop 35).take 5 = ["נגיעת", "רחם", "מקדשה", "והא", "ליכא"]) ∧
    (consecrates c true false = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PassageWithoutContact
