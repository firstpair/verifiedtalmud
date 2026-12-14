import VerifiedTalmud.Catalog
/-! 37b:4–5. The flags mark the Rabbis’ view and a pot used that day. On this explanation a pot used that day does not yet spoil the taste, so forbidding it is no exception. They hold that even a pot used that day spoils the taste a little. -/
namespace Talmud.PotUsedThatDay
open Catalog

def paragraph4 : List String := ["ולר\"ע", "נמי", "הא", "חידוש", "הוא", "אמר", "רב", "הונא", "בר", "חייא", "לא", "אסרה", "תורה", "אלא", "לקדירה", "בת", "יומא", "דלאו", "נותן", "טעם", "לפגם", "הוא"]
def paragraph5 : List String := ["ורבנן", "קדירה", "בת", "יומא", "נמי", "אי", "אפשר", "דלא", "פגמה", "פורתא"]

def words : List String := paragraph4 ++ paragraph5
abbrev impairsTaste (rabbisView usedToday : Bool) := rabbisView || !usedToday

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chiya» then decide ((words.drop 6).take 4 = ["רב", "הונא", "בר", "חייא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-huna-b-chiya» = true ∧
     (words.drop 10).take 7 = ["לא", "אסרה", "תורה", "אלא", "לקדירה", "בת", "יומא"]) ∧
    (impairsTaste false true = false ∧ impairsTaste r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-huna-b-chiya» = true ∧
     (words.drop 27).take 5 = ["אי", "אפשר", "דלא", "פגמה", "פורתא"]) ∧
    (impairsTaste true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.PotUsedThatDay
