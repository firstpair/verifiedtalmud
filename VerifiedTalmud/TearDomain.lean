import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TearDomain
open Catalog
set_option autoImplicit false

def rents (p : Person) (a b n : Nat) := p=«shmuel-(amora)» ∧ ((a=0 ∧ b=0 ∧ n=0) ∨ (0<a ∧ 0<b ∧ n=2) ∨ ((a=0 ∧ 0<b ∨ b=0 ∧ 0<a) ∧ n=1))

def attribution8 : List String := ["מת", "אביו", "מת", "אמו", "מת", "אחיו", "מתה", "אחותו", "קורע", "קרע", "אחד", "לכולן", "רבי", "יהודה", "בן", "בתירה", "אומר", "על", "כולן", "קרע", "אחד", "על", "אביו", "ואמו", "קרע", "אחד", "לפי", "שאין", "מוסיפין", "על", "קרע", "אביו", "ואמו"]
def attribution9 : List String := ["מאי", "טעמא", "אמר", "רב", "נחמן", "בר", "יצחק", "לפי", "שאינן", "בתוספת"]

def participant (p : Person) : Bool :=
  if p = «yehuda-ben-beteira-unspecified» then decide ((attribution8.drop 12).take 4 = ["רבי", "יהודה", "בן", "בתירה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((attribution9.drop 3).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem difference (a b n : Nat) (h : rents «shmuel-(amora)» a b n) : (participant «yehuda-ben-beteira-unspecified» = true ∧
     participant «rav-nahman-b-yitzhak» = true) ∧
    (1<n ↔ 0<a ∧ 0<b) := by
  refine ⟨by decide, ?_⟩
  unfold rents at *
  grind

theorem cap (a b n : Nat) (h : rents «shmuel-(amora)» a b n) : (participant «yehuda-ben-beteira-unspecified» = true ∧
     participant «rav-nahman-b-yitzhak» = true) ∧
    (n≤2 ∧ n≤a+b ∧ (a+b>2 → n<a+b)) := by
  refine ⟨by decide, ?_⟩
  unfold rents at *
  grind

end Talmud.TearDomain
