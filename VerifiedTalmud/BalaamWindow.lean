import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BalaamWindow
open Catalog
set_option autoImplicit false

def opportunity (p : Person) (anger : Nat → Prop) (a b : Nat) := p=«balaam» ∧ (∃ d : Nat, a≤d ∧ d≤b ∧ anger d)

def attribution6 : List String := ["והיינו", "דקאמר", "להו", "נביא", "לישראל", "(מיכה", "ו,", "ה)", "עמי", "זכר", "נא", "מה", "יעץ", "בלק", "מלך", "מואב", "ומה", "ענה", "אותו", "בלעם", "בן", "בעור", "מן", "השטים", "ועד", "הגלגל", "למען", "דעת", "צדקות", "ה'", "מאי", "למען", "דעת", "צדקות", "ה'", "אמר", "להן", "הקב\"ה", "לישראל", "דעו", "נא", "כמה", "צדקות", "עשיתי", "עמכם", "שלא", "כעסתי", "כל", "אותן", "הימים", "בימי", "בלעם", "הרשע", "שאילמלא", "כעסתי", "כל", "אותן", "הימים", "לא", "נשתייר", "משונאיהן", "של", "ישראל", "שריד", "ופליט"]

def participant (p : Person) : Bool :=
  if p = «micah» then decide ((attribution6.drop 5).take 1 = ["(מיכה"]) else
  if p = «balaq» then decide ((attribution6.drop 13).take 1 = ["בלק"]) else
  if p = «beor-father-of-balaam» then decide ((attribution6.drop 21).take 1 = ["בעור"]) else
  false

theorem closed (anger : Nat → Prop) (a b : Nat) (h : ∀ d : Nat, a≤d → d≤b → ¬anger d) : (participant «micah» = true ∧
     participant «balaq» = true ∧
     participant «beor-father-of-balaam» = true) ∧
    (¬opportunity «balaam» anger a b) := by
  refine ⟨by decide, ?_⟩
  unfold opportunity at *
  grind

theorem subinterval (anger : Nat → Prop) (a b i j : Nat) (h : ¬opportunity «balaam» anger a b) (x : a≤i) (y : j≤b) : (participant «micah» = true ∧
     participant «balaq» = true ∧
     participant «beor-father-of-balaam» = true) ∧
    (¬opportunity «balaam» anger i j) := by
  refine ⟨by decide, ?_⟩
  unfold opportunity at *
  grind

end Talmud.BalaamWindow
