import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 75b:20–21. A true flag marks a flavor that improves the food. A detrimental flavor is permitted on this view. His answer limits the Torah prohibition to the pot whose absorbed flavor still improves food. Compare two pots by that flag alone. -/
namespace Talmud.OnlySameDayPot
open Catalog

def paragraph20 : List String := ["ולמאן", "דאמר", "נותן", "טעם", "לפגם", "מותר", "גיעולי", "עובדי", "כוכבים", "דאסר", "רחמנא", "היכי", "משכחת", "לה"]
def paragraph21 : List String := ["אמר", "רב", "חייא", "בריה", "דרב", "הונא", "לא", "אסרה", "תורה", "אלא", "קדירה"]

def words : List String := paragraph20 ++ paragraph21
abbrev forbidden (improves : Bool) := improves

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav-huna» then decide ((words.drop 16).take 4 = ["חייא", "בריה", "דרב", "הונא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-hiyya-b-rav-huna» = true ∧
     (words.drop 2).take 4 = ["נותן", "טעם", "לפגם", "מותר"]) ∧
    (forbidden i = false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-hiyya-b-rav-huna» = true ∧
     (words.drop 20).take 5 = ["לא", "אסרה", "תורה", "אלא", "קדירה"]) ∧
    (forbidden a ≠ forbidden b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OnlySameDayPot
