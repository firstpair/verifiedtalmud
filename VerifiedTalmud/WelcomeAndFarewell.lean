import VerifiedTalmud.Catalog
/-! 105b:3. The two timing preferences within the available interval. The response is anonymous in this paragraph. -/
namespace Talmud.WelcomeAndFarewell
open Catalog

def words : List String := ["א\"ל", "אנא", "לא", "חכימא'", "אנא", "ולא", "חוזאה", "אנא", "ולא", "יחידא'", "אנא", "אלא", "גמרנא", "וסדרנא", "אנא", "וכן", "מורין", "בבי", "מדרשא", "כוותי", "שאני", "לן", "בין", "עיולי", "יומא", "לאפוקי", "יומא", "עיולי", "יומא", "כל", "כמה", "דמקדמינן", "ליה", "עדיף", "ומחבבינן", "ליה", "אפוקי", "יומא", "מאחרינן", "ליה", "כי", "היכי", "דלא", "ליהוי", "עלן", "כטונא"]

def preferred (entry : Bool) (a b : Nat) : Prop := if entry then a < b else b < a

theorem opposites (a b : Nat) :
    ((words.drop 27).take 7 = ["עיולי", "יומא", "כל", "כמה", "דמקדמינן", "ליה", "עדיף"] ∧
     (words.drop 36).take 4 = ["אפוקי", "יומא", "מאחרינן", "ליה"]) ∧
    (preferred true a b ↔ preferred false b a) := by
  refine ⟨by decide, ?_⟩
  simp [preferred]

theorem transitive (entry : Bool) (a b c : Nat) :
    ((words.drop 20).take 7 = ["שאני", "לן", "בין", "עיולי", "יומא", "לאפוקי", "יומא"]) ∧
    (preferred entry a b → preferred entry b c → preferred entry a c) := by
  refine ⟨by decide, ?_⟩
  cases entry <;> simp [preferred] <;> omega

end Talmud.WelcomeAndFarewell
