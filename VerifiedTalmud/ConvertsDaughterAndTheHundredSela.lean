import VerifiedTalmud.Catalog
/-! 44a:11–12. When she was not both conceived and born in sanctity she receives nothing; when both were in sanctity she receives the full one hundred sela like any Jewish woman. The flags mark birth in sanctity and a betrothed maiden who committed adultery. Birth in sanctity is enough for stoning, even if conception was not. -/
namespace Talmud.ConvertsDaughterAndTheHundredSela
open Catalog

def paragraph11 : List String := ["מתני׳", "הגיורת", "שנתגיירה", "בתה", "עמה", "וזינתה", "הרי", "זו", "בחנק", "אין", "לה", "לא", "פתח", "בית", "האב", "ולא", "מאה", "סלע"]
def paragraph12 : List String := ["היתה", "הורתה", "שלא", "בקדושה", "ולידתה", "בקדושה", "הרי", "זו", "בסקילה", "ואין", "לה", "לא", "פתח", "בית", "האב", "ולא", "מאה", "סלע", "היתה", "הורתה", "ולידתה", "בקדושה", "הרי", "היא", "כבת", "ישראל", "לכל", "דבריה"]

def words : List String := paragraph11 ++ paragraph12
abbrev fineOwed (bornInSanctity conceivedInSanctity : Bool) (sela : Nat) : Nat := if bornInSanctity && conceivedInSanctity then sela else 0
abbrev stoned (bornInSanctity betrothedMaiden : Bool) : Bool := bornInSanctity && betrothedMaiden

theorem textualCase (n : Nat) :
    ((words.drop 9).take 9 = ["אין", "לה", "לא", "פתח", "בית", "האב", "ולא", "מאה", "סלע"]) ∧
    (n = 100 → fineOwed true true n = 100 ∧ fineOwed true false n = 0) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  exact ⟨rfl, rfl⟩

theorem consequence (b m : Bool) :
    ((words.drop 18).take 9 = ["היתה", "הורתה", "שלא", "בקדושה", "ולידתה", "בקדושה", "הרי", "זו", "בסקילה"]) ∧
    (stoned b m = true ↔ b = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

end Talmud.ConvertsDaughterAndTheHundredSela
