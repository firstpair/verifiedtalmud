import VerifiedTalmud.Catalog
/-! 8a:22–23. The flags mark that they admit each other’s claims and that they have witnesses. Either suffices to divide without an oath. The flags mark that the lifter acquires for himself and that he lifted the item. Since he acquires for himself he acquires for his fellow too; both are needed. -/
namespace Talmud.MigoForHisFellow
open Catalog

def paragraph22 : List String := ["אלא", "מסיפא", "בזמן", "שהן", "מודין", "או", "שיש", "להן", "עדים", "חולקין", "בלא", "שבועה", "במאי", "אי", "במקח", "וממכר", "צריכא", "למימר", "אלא", "לאו", "במציאה", "ושמע", "מינה", "המגביה", "מציאה", "לחבירו", "קנה", "חבירו"]
def paragraph23 : List String := ["ורבא", "אמר", "לך", "מגו", "דזכי", "לנפשיה", "זכי", "נמי", "לחבריה:"]

def words : List String := paragraph22 ++ paragraph23
abbrev divideWithoutOath (admit witnesses : Bool) : Bool := admit || witnesses
abbrev acquiresForFellow (acquiresForSelf lifts : Bool) : Bool := acquiresForSelf && lifts

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 28).take 1 = ["ורבא"]) else
  false

theorem textualCase (a w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 10 = ["בזמן", "שהן", "מודין", "או", "שיש", "להן", "עדים", "חולקין", "בלא", "שבועה"]) ∧
    (divideWithoutOath a w = false ↔ a = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

theorem consequence (s l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 31).take 5 = ["מגו", "דזכי", "לנפשיה", "זכי", "נמי"]) ∧
    (acquiresForFellow s l = true ↔ s = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.MigoForHisFellow
