import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 105b:17. Rabbi Yoḥanan reads Balaam’s blessings as reversals of intended negatives.
MODEL: Test this inference for two themes on which reversal is assumed, without asserting that every blessing has that origin.
-/
namespace Talmud.BalaamReversals
open Catalog

def test (v : Person) (speaker : Person) (wishA wishB saidA saidB : Prop) := v=«rabbi-yochanan-b-napacha» ∧ speaker=«balaam» ∧ (saidA ↔ ¬wishA) ∧ (saidB ↔ ¬wishB)

def attribution17 : List String := ["א\"ר", "יוחנן", "מברכתו", "של", "אותו", "רשע", "אתה", "למד", "מה", "היה", "בלבו", "ביקש", "לומר", "שלא", "יהו", "להם", "בתי", "כנסיות", "ובתי", "מדרשות", "(במדבר", "כד,", "ה)", "מה", "טובו", "אהליך", "יעקב", "לא", "תשרה", "שכינה", "עליהם", "ומשכנותיך", "ישראל", "לא", "תהא", "מלכותן", "נמשכת", "כנחלים", "נטיו", "לא", "יהא", "להם", "זיתים", "וכרמים", "כגנות", "עלי", "נהר", "לא", "יהא", "ריחן", "נודף", "כאהלים", "נטע", "ה'"]

def participant (p : Person) : Bool :=
  if p = «jacob» then decide ((attribution17.drop 26).take 1 = ["יעקב"]) else
  false

theorem criterion (a b c d : Prop) (h : test «rabbi-yochanan-b-napacha» «balaam» a b c d) :
    (participant «jacob» = true) ∧
    ((a ↔ b) ↔ (c ↔ d)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«balaam»] at * <;> grind

theorem boundary (a b c d x y : Prop) (h : test «rabbi-yochanan-b-napacha» «balaam» a b c d) (k : test «rabbi-yochanan-b-napacha» «balaam» x y c d) :
    (participant «jacob» = true) ∧
    ((a ↔ x) ∧ (b ↔ y)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«balaam»] at * <;> grind

end Talmud.BalaamReversals
