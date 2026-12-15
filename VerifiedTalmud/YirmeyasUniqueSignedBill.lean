import VerifiedTalmud.Catalog
/-! 18b:15. Restrict the domain to bills bearing the name Yosef ben Shimon. The predicate fixes the same signing witnesses. Treat the name as a common document label. Two distinct bills in that class can defeat uniqueness without the testimony. -/
namespace Talmud.YirmeyasUniqueSignedBill
open Catalog

def words : List String := ["ר'", "ירמיה", "אמר", "כגון", "דקא", "אמרי", "עדים", "מעולם", "לא", "חתמנו", "אלא", "על", "גט", "אחד", "של", "יוסף", "בן", "שמעון"]

abbrev uniqueBill (signed : Nat → Prop) := ∀ a b, signed a → signed b → a = b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["ר'", "ירמיה"]) else
  false

theorem textualCase (signed : Nat → Prop) (found sought : Nat) (h : uniqueBill signed) (a : signed found) (b : signed sought) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 7 = ["ר'", "ירמיה", "אמר", "כגון", "דקא", "אמרי", "עדים"] ∧
     (words.drop 7).take 7 = ["מעולם", "לא", "חתמנו", "אלא", "על", "גט", "אחד"]) ∧
    (found = sought) := by
  refine ⟨by decide, ?_⟩
  exact h _ _ a b

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 14).take 4 = ["של", "יוסף", "בן", "שמעון"]) ∧
    (¬ uniqueBill (fun _ => True)) := by
  refine ⟨by decide, ?_⟩
  intro h; exact Nat.zero_ne_one (h 0 1 trivial trivial)

end Talmud.YirmeyasUniqueSignedBill
