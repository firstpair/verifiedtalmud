import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 2b:9. Shmuel identifies the court-reliance exemption with Rabbi Yehuda, contrasting the Sages’ liability.
MODEL: Count otherwise liable individual cases distinguished by acting independently or on the ruling. Exclude collective liabilities.
-/
namespace Talmud.IndividualRelianceOffering
open Catalog

def test (v w : Person) (i c n : Nat) := v=«shmuel-(amora)» ∧ w=«rabbi-yehudah-b-ilai» ∧ (n=i ∧ n≤i+c)

def attribution9 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "זו", "דברי", "ר'", "יהודה", "אבל", "חכמים", "אומרים", "יחיד", "שעשה", "בהוראת", "ב\"ד", "חייב", "מאי", "ר'", "יהודה", "דתניא", "אם", "נפש", "אחת", "תחטא", "בשגגה", "בעשותה", "הרי", "אלו", "ג'", "מעוטין", "העושה", "מפי", "עצמו", "חייב", "בהוראת", "ב\"ד", "פטור"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution9.drop 0).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  false

theorem criterion (i c n : Nat) (h : test «shmuel-(amora)» «rabbi-yehudah-b-ilai» i c n) :
    (participant «rav-yehudah-b-yechezkel» = true) ∧
    (i+c-n=c ∧ (n=i+c ↔ c=0)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (i c n k : Nat) (h : test «shmuel-(amora)» «rabbi-yehudah-b-ilai» i c n) (q : k≤c) :
    (participant «rav-yehudah-b-yechezkel» = true) ∧
    (test «shmuel-(amora)» «rabbi-yehudah-b-ilai» (i+k) (c-k) (n+k) ∧ (n+k=i+c ↔ k=c)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.IndividualRelianceOffering
