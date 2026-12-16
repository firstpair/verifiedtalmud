import VerifiedTalmud.Catalog
/-! 87b:8. Model the four slots as the quotation here lists them, without deciding the later question about the form of the closing prayer. Pair each listed category with the four positions in the quoted schedule. These are distinct category and prayer pairs, not a count of actual days in a year. -/
namespace Talmud.ThreeOccasionsAndFourPriestlyBlessings
open Catalog

def words : List String := ["תנן", "התם", "בשלשה", "פרקים", "בשנה", "כהנים", "נושאין", "את", "כפיהן", "ארבעה", "פעמים", "ביום", "בשחרית", "במוסף", "במנחה", "ובנעילת", "שערים", "ואלו", "הן", "שלשה", "פרקים", "בתעניות", "ובמעמדות", "וביום", "הכפורים"]

abbrev orders974 := ["שחרית","מוסף","מנחה","נעילת שערים"]
abbrev days974 := ["תעניות","מעמדות","יום הכפורים"]
abbrev schedule974 := days974.flatMap fun d => orders974.map fun p => (d,p)

theorem textualCase  :
    ((words.drop 2).take 10 = ["בשלשה", "פרקים", "בשנה", "כהנים", "נושאין", "את", "כפיהן", "ארבעה", "פעמים", "ביום"] ∧
     (words.drop 12).take 5 = ["בשחרית", "במוסף", "במנחה", "ובנעילת", "שערים"]) ∧
    (orders974.length = 4 ∧ orders974[3]? = some "נעילת שערים" ∧ orders974.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 8 = ["ואלו", "הן", "שלשה", "פרקים", "בתעניות", "ובמעמדות", "וביום", "הכפורים"]) ∧
    (schedule974.length = 12 ∧ schedule974.Nodup ∧ (schedule974.filter fun p => p.2 == "נעילת שערים").length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeOccasionsAndFourPriestlyBlessings
