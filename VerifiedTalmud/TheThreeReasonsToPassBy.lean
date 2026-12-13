import VerifiedTalmud.Catalog
/-! 30a:14–16. Model the three stated grounds for passing by lost property. An increase from equal loss to greater personal loss changes the decision exactly when neither of the first two exceptions applies. For a priest facing the cemetery restriction the model allows passing by however large the other loss. For any such loss one can exhibit a greater one that would still leave this ground unchanged. -/
namespace Talmud.TheThreeReasonsToPassBy
open Catalog

def paragraph14 : List String := ["מצא", "שק", "או", "קופה", "[וכל", "דבר]", "שאין", "דרכו", "ליטול", "הרי", "זה", "לא", "יטול:", "מנהני", "מילי", "דת\"ר", "(דברים", "כב,", "א)", "והתעלמת", "פעמים", "שאתה", "מתעלם", "ופעמים", "שאי", "אתה", "מתעלם"]
def paragraph15 : List String := ["הא", "כיצד", "היה", "כהן", "והיא", "בבית", "הקברות", "או", "שהיה", "זקן", "ואינה", "לפי", "כבודו", "או", "שהיתה", "מלאכה", "שלו", "מרובה", "משל", "חבירו", "לכך", "נאמר", "והתעלמת", "מהם"]
def paragraph16 : List String := ["למאי", "איצטריך", "קרא", "אילימא", "לכהן", "והיא", "בבית", "הקברות", "פשיטא", "האי", "עשה", "והאי", "לא", "תעשה", "ועשה", "ולא", "אתי", "עשה", "ודחי", "את", "לא", "תעשה", "ועשה", "ותו", "לא", "דחינן", "איסורא", "מקמי", "ממונא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
def mayPass (cemetery dignity : Bool) (own other : Nat) := cemetery = true ∨ dignity = true ∨ other < own

theorem textualCase (c d : Bool) (n : Nat) :
    ((words.drop 29).take 5 = ["היה", "כהן", "והיא", "בבית", "הקברות"] ∧
     (words.drop 34).take 6 = ["או", "שהיה", "זקן", "ואינה", "לפי", "כבודו"] ∧
     (words.drop 40).take 7 = ["או", "שהיתה", "מלאכה", "שלו", "מרובה", "משל", "חבירו"]) ∧
    ((mayPass c d (n+1) n ∧ ¬ mayPass c d n n) ↔ c = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> simp [mayPass]

theorem consequence  :
    ((words.drop 54).take 6 = ["אילימא", "לכהן", "והיא", "בבית", "הקברות", "פשיטא"] ∧
     (words.drop 74).take 6 = ["ותו", "לא", "דחינן", "איסורא", "מקמי", "ממונא"]) ∧
    (∀ a b : Nat, ∃ c, b < c ∧ a < c ∧ mayPass true false a c) := by
  refine ⟨by decide, ?_⟩
  intro a b; exact ⟨a+b+1, by omega, by omega, Or.inl rfl⟩

end Talmud.TheThreeReasonsToPassBy
