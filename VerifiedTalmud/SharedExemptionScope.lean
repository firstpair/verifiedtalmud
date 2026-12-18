import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 23a:15-16. The reconciliation treats Rabbi Yehuda’s shared exemption as incomplete rather than exclusive, unlike Rabbi Meir.
MODEL: The two grounds represent the first and second conditions in the baraita. Test only whether exemption applies, not the penalty.
-/
namespace Talmud.SharedExemptionScope
open Catalog

def test (v : Person) (f a b : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ (a ∨ f ∧ b)) ∨ (v=«rabbi-meir» ∧ a)

def attribution16 : List String := ["והתניא", "רבי", "יהודה", "אומר", "אחד", "האיש", "ואחד", "האשה", "בריעי", "אמר", "רב", "נחמן", "בר", "יצחק", "שניהם", "שוין", "בריעי"]

def participant (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((attribution16.drop 10).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem criterion (f a b : Prop) :
    (participant «rav-nahman-b-yitzhak» = true) ∧
    (test «rabbi-yehudah-b-ilai» f a b ∧ ¬test «rabbi-meir» f a b ↔ f ∧ ¬a ∧ b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

theorem boundary (a b : Prop) :
    (participant «rav-nahman-b-yitzhak» = true) ∧
    ((test «rabbi-yehudah-b-ilai» True a b ↔ test «rabbi-meir» True a b) ↔ (a ∨ ¬b)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

end Talmud.SharedExemptionScope
