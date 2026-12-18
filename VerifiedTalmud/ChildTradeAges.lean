import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 59a:14-15. Rav Yehuda indicates six or seven for a child’s movable goods transactions. The final teaching gives nine or ten, reconciled by differences in acuity.
MODEL: Compare earliest eligible ages from these two examples as individual thresholds. No universal legal age is inferred.
-/
namespace Talmud.ChildTradeAges
open Catalog

def test (v : Person) (early late : Nat) := v=«rav-yehudah-b-yechezkel» ∧ 6≤early ∧ early≤7 ∧ 9≤late ∧ late≤10

def attribution14 : List String := ["הפעוטות", "מקחן", "מקח", "וממכרן", "ממכר", "במטלטלין:", "ועד", "כמה", "מחוי", "רב", "יהודה", "לרב", "יצחק", "בריה", "כבר", "שית", "כבר", "שב", "רב", "כהנא", "אמר", "כבר", "שב", "כבר", "תמני", "במתניתא", "תנא", "כבר", "תשע", "כבר", "עשר"]
def attribution15 : List String := ["ולא", "פליגי", "כל", "חד", "וחד", "לפי", "חורפיה", "וטעמא", "מאי", "א\"ר", "אבא", "בר", "יעקב", "א\"ר", "יוחנן", "משום", "כדי", "חייו"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((attribution14.drop 11).take 3 = ["לרב", "יצחק", "בריה"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution14.drop 18).take 2 = ["רב", "כהנא"]) else
  if p = «rabbi-abba-b-yaakov» then decide ((attribution15.drop 10).take 3 = ["אבא", "בר", "יעקב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution15.drop 14).take 1 = ["יוחנן"]) else
  false

theorem criterion (e l : Nat) (h : test «rav-yehudah-b-yechezkel» e l) :
    (participant «rav-yitzhak-b-rav-yehudah» = true ∧
     participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbi-abba-b-yaakov» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (2≤l-e ∧ l-e≤4 ∧ (l-e=4 ↔ e=6 ∧ l=10)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (d : Nat) :
    (participant «rav-yitzhak-b-rav-yehudah» = true ∧
     participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbi-abba-b-yaakov» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((∀ e l, test «rav-yehudah-b-yechezkel» e l → e≤d ∧ d<l) ↔ d=7 ∨ d=8) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have q := h 7 9 (by simp [test])
    omega
  · intro h e l k
    simp [test] at k <;> omega

end Talmud.ChildTradeAges
