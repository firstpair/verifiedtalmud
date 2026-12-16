import VerifiedTalmud.Catalog
/-! 31b:9–10. The challenge takes hadar to require beauty. This test isolates that word alone. The reply treats year-to-year persistence on the tree as the identifying feature of the fruit. The readings differ if exactly one feature is present. -/
namespace Talmud.HadarFromYearToYear
open Catalog

def paragraph9 : List String := ["ואלא", "לרבי", "יהודה", "הא", "כתיב", "הדר"]
def paragraph10 : List String := ["ההוא", "הדר", "באילנו", "משנה", "לשנה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev hadar165 (dwellingReading beautiful persists : Bool) := if dwellingReading then persists else beautiful

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (b p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["ואלא", "לרבי", "יהודה", "הא", "כתיב", "הדר"]) ∧
    (hadar165 false b p = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

theorem consequence (b p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 5 = ["ההוא", "הדר", "באילנו", "משנה", "לשנה:"]) ∧
    (hadar165 true b p ≠ hadar165 false b p ↔ b ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

end Talmud.HadarFromYearToYear
