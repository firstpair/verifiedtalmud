import VerifiedTalmud.Catalog
/-! 8:10:4. Count the two introductory words separately from the three-word reading. The aligned English places flight first. The Hebrew places the one-word subject after the two-word phrase. This is a textual observation. -/
namespace Talmud.TheReadingOfTheFlightClause
open Catalog

def words : List String := ["כֵּינִי", "מַתְנִיתָה.", "שֶׁתְּחִילַּת", "נְפִילָה", "נִיסָה."]

abbrev gloss1213 := words.drop 2
abbrev beginning1213 := gloss1213.take 2
abbrev flight1213 := gloss1213.drop 2

theorem textualCase  :
    ((words.drop 0).take 5 = ["כֵּינִי", "מַתְנִיתָה.", "שֶׁתְּחִילַּת", "נְפִילָה", "נִיסָה."]) ∧
    (words.length = 5 ∧ gloss1213.length = 3 ∧ beginning1213 ++ flight1213 = gloss1213) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["שֶׁתְּחִילַּת", "נְפִילָה", "נִיסָה."]) ∧
    (flight1213.length = 1 ∧ flight1213 ++ beginning1213 ≠ gloss1213 ∧ gloss1213.getLast? = flight1213.head?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheReadingOfTheFlightClause
