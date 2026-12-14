import VerifiedTalmud.Catalog
/-! 44b:15. A true flag marks a pot used that day. The statement is by Rav Ḥiyya son of Rav Huna, who has no catalog entry. The conclusion is that such a pot does not impart a spoiled taste. -/
namespace Talmud.SameDayPot
open Catalog

def words : List String := ["ורבי", "עקיבא", "כדרב", "חייא", "בריה", "דרב", "הונא", "דאמר", "לא", "אסרה", "תורה", "אלא", "בקדירה", "בת", "יומא", "הלכך", "לאו", "נותן", "טעם", "לפגם", "הוא"]

abbrev forbidden (sameDay : Bool) := sameDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 1 = ["עקיבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 7 = ["לא", "אסרה", "תורה", "אלא", "בקדירה", "בת", "יומא"]) ∧
    (forbidden d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 6 = ["הלכך", "לאו", "נותן", "טעם", "לפגם", "הוא"]) ∧
    (forbidden a = forbidden b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SameDayPot
