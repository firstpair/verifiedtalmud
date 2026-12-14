import VerifiedTalmud.Catalog
/-! 4a:6. The flags record that a search took place and that merit was found. Rabbi Alexandri reads the verb as a search of records. No outcome is assumed before the search. -/
namespace Talmud.SearchingTheRecords
open Catalog

def words : List String := ["והיינו", "דאמר", "רבי", "אלכסנדרי", "מאי", "דכתיב", "(זכריה", "יב,", "ט)", "והיה", "ביום", "ההוא", "אבקש", "להשמיד", "את", "כל", "הגוים", "אבקש", "ממי", "אמר", "הקב\"ה", "אבקש", "בניגני", "שלהם", "אם", "יש", "להם", "זכות", "אפדם", "ואם", "לאו", "אשמידם"]

abbrev destroyed (searched merit : Bool) := searched && !merit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-alexandri» then decide ((words.drop 3).take 1 = ["אלכסנדרי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-alexandri» = true ∧
     (words.drop 24).take 8 = ["אם", "יש", "להם", "זכות", "אפדם", "ואם", "לאו", "אשמידם"]) ∧
    (destroyed true m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s m : Bool) :
    (inPassage «rabbi-alexandri» = true ∧
     (words.drop 21).take 3 = ["אבקש", "בניגני", "שלהם"]) ∧
    (destroyed s m = true ↔ s = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.SearchingTheRecords
