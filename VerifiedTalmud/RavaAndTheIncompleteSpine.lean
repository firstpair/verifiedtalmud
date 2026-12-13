import VerifiedTalmud.Catalog
/-! 52a:4–5. With the grave treated as an independent ground, the readings differ only outside a grave and only when exactly one qualifying structure is present. With neither a qualifying spine nor a skull, both tests give the same verdict regardless of location. Restoring the spine alone distinguishes them outside the grave. The unstated converse cannot be read off the damaged case. -/
namespace Talmud.RavaAndTheIncompleteSpine
open Catalog

def paragraph4 : List String := ["השדרה", "והגולגולת:", "איבעיא", "להו", "שדרה", "וגולגולת", "תנן", "או", "דלמא", "או", "שדרה", "או", "גולגולת", "אמר", "רבא", "ת\"ש", "שדרה", "שגירד", "רוב", "עילעין", "שבה", "טהורה", "ובקבר", "אפילו", "משוברת", "או", "מפורקת", "טמאה", "מפני", "הקבר"]
def paragraph5 : List String := ["טעמא", "משום", "דגירד", "הא", "לא", "גירד", "טמא", "ש\"מ", "או", "שדרה", "או", "גולגולת", "קתני", "הא", "לא", "קתני", "הא", "קמ\"ל", "דכי", "גירד", "טהורה", "אידך", "תיבעי", "לך"]

def words : List String := paragraph4 ++ paragraph5
def ruling (either intact skull grave : Bool) := grave || (intact && skull) || (either && (intact || skull))

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 1 = ["רבא"]) else
  false

theorem textualCase (a b g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 9 = ["שדרה", "וגולגולת", "תנן", "או", "דלמא", "או", "שדרה", "או", "גולגולת"] ∧
     (words.drop 22).take 8 = ["ובקבר", "אפילו", "משוברת", "או", "מפורקת", "טמאה", "מפני", "הקבר"]) ∧
    (ruling true a b g ≠ ruling false a b g ↔ g = false ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 6 = ["שדרה", "שגירד", "רוב", "עילעין", "שבה", "טהורה"] ∧
     (words.drop 43).take 3 = ["הא", "לא", "קתני"] ∧
     (words.drop 51).take 3 = ["אידך", "תיבעי", "לך"]) ∧
    (ruling true false false g = ruling false false false g ∧ (ruling true true false g ≠ ruling false true false g ↔ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RavaAndTheIncompleteSpine
