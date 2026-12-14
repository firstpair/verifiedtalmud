import VerifiedTalmud.Catalog
/-! 51a:18. Count this world and the world to come once each. Let c be the contents and f the capacity in one measure. -/
namespace Talmud.TwoWorldsInheritance
open Catalog

def words : List String := ["א\"ר", "יוחנן", "כל", "המברך", "על", "כוס", "מלא", "נותנין", "לו", "נחלה", "בלי", "מצרים", "שנאמר", "(דברים", "לג,", "כג)", "ומלא", "ברכת", "ה'", "ים", "ודרום", "ירשה", "ר'", "יוסי", "בר", "חנינא", "אומר", "זוכה", "ונוחל", "שני", "עולמים", "העולם", "הזה", "והעולם", "הבא"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 23).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 27).take 8 = ["זוכה", "ונוחל", "שני", "עולמים", "העולם", "הזה", "והעולם", "הבא"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c f : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 2).take 5 = ["כל", "המברך", "על", "כוס", "מלא"]) ∧
    (c ≤ f → c = f → f - c = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoWorldsInheritance
