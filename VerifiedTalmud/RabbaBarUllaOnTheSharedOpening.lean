import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:18. Use true for day and false for night. Each service begins with its own theme and includes the other by the reported rule. Require both themes to be included for the joint scope of the opening. Leave other blessings outside this inference. -/
namespace Talmud.RabbaBarUllaOnTheSharedOpening
open Catalog

def words : List String := ["אלא", "כיון", "דאמר", "רבה", "בר", "עולא", "כדי", "להזכיר", "מדת", "יום", "בלילה", "ומדת", "לילה", "ביום", "כי", "קאמר", "ברכה", "ומלכות", "מעיקרא", "אתרוייהו", "קאמר"]

abbrev mentions (dayService dayTheme crossMention : Bool) := (dayService == dayTheme) || crossMention
abbrev both (dayService crossMention : Bool) := mentions dayService true crossMention && mentions dayService false crossMention

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-ulla» then decide ((words.drop 3).take 3 = ["רבה", "בר", "עולא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 3).take 11 = ["רבה", "בר", "עולא", "כדי", "להזכיר", "מדת", "יום", "בלילה", "ומדת", "לילה", "ביום"]) ∧
    (mentions d (!d) true = true ∧ mentions d (!d) false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d c : Bool) :
    (inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 14).take 7 = ["כי", "קאמר", "ברכה", "ומלכות", "מעיקרא", "אתרוייהו", "קאמר"]) ∧
    (both d c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

end Talmud.RabbaBarUllaOnTheSharedOpening
