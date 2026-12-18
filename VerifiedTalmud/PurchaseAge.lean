import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PurchaseAge
open Catalog
set_option autoImplicit false

/-! Bekhorot 56a. SOURCE: Rabbi Elazar's reply to Rabbi
Shimon ben Elyakim treats entry into the tithe pen as relevant.
DISPUTE: ordinary eligibility versus anticipation after birth.
MODELING: day zero is before birth, day one the day of birth.
This models the purchase exclusion, not the full tithe law. -/
inductive Entry where | ordinary | early
def position : Entry → Person
  | .ordinary => «rabbi-elazar-b-pedat»
  | .early => «rabbi-shimon-b-yehudah»

def starts : Entry → Nat | .ordinary => 8 | .early => 1

def excluded (e : Entry) (day : Nat) := starts e ≤ day

def attribution8 : List String := ["גופא", "א\"ר", "אסי", "א\"ר", "יוחנן", "לקח", "עשרה", "עוברים", "במעי", "אמן", "כולן", "נכנסין", "לדיר", "להתעשר", "והא", "אנן", "תנן", "הלקוח", "או", "שניתן", "לו", "במתנה", "פטור", "מן", "מעשר", "בהמה"]
def attribution9 : List String := ["א\"ר", "אלעזר", "ר'", "יוחנן", "חזאי", "בחילמא", "מילתא", "מעליא", "אמינא", "א\"ק", "תעשה", "בשעת", "עשייה", "מיעט", "הכתוב", "איתיביה", "ר'", "שמעון", "בן", "אליקים", "לר'", "אלעזר", "הלקוח", "חל", "על", "מחוסר", "זמן"]
def attribution10 : List String := ["אמר", "ליה", "זו", "אינה", "משנה", "ואם", "תמצא", "לומר", "משנה", "ר\"ש", "בן", "יהודה", "היא", "משום", "ר\"ש", "דאמר", "מחוסר", "זמן", "נכנס", "לדיר", "להתעשר", "והרי", "הוא", "כבכור", "מה", "בכור", "קדוש", "לפני", "זמנו", "וקרב", "לאחר", "זמנו", "אף", "מחוסר", "זמן", "קדוש", "לפני", "זמנו", "וקרב", "לאחר", "זמנו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution8.drop 1).take 2 = ["א\"ר", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution8.drop 3).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution9.drop 0).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «rabbi-shimon-b-eliyakim» then decide ((attribution9.drop 16).take 4 = ["ר'", "שמעון", "בן", "אליקים"]) else
  if p = «rabbi-shimon-b-yehudah» then decide ((attribution10.drop 9).take 3 = ["ר\"ש", "בן", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((attribution10.drop 13).take 2 = ["משום", "ר\"ש"]) else
  false

theorem disputed_days (v w : Entry) (d : Nat)
    (h : position v = «rabbi-elazar-b-pedat»)
    (k : position w = «rabbi-shimon-b-yehudah») :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-shimon-b-eliyakim» = true ∧
     participant «rabbi-shimon-b-yehudah» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((¬ (excluded v d ↔ excluded w d)) ↔ 1 ≤ d ∧ d < 8) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases w <;>
    simp [position,«rabbi-elazar-b-pedat»,«rabbi-shimon-b-yehudah»,excluded,starts] at *
  omega

theorem prenatal_only (d : Nat) :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-shimon-b-eliyakim» = true ∧
     participant «rabbi-shimon-b-yehudah» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((∀ e, ¬ excluded e d) ↔ d = 0) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have k := h .early
    simp [excluded,starts] at k
    omega
  · intro h e
    cases e <;> simp [excluded,starts,h]

def challenge (p : Person) (e : Entry) :=
  (p = «rabbi-shimon-b-eliyakim» ∧ ∀ d, 0 < d → d < 8 → excluded e d) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ ¬ excluded e 0)

theorem baraita_selects (e : Entry) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-shimon-b-eliyakim» = true ∧
     participant «rabbi-shimon-b-yehudah» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (challenge «rabbi-shimon-b-eliyakim» e ↔ position e = «rabbi-shimon-b-yehudah») := by
  refine ⟨by decide, ?_⟩
  cases e <;> simp [challenge,«rabbi-shimon-b-eliyakim»,«rabbi-yochanan-b-napacha»,excluded,starts,position,«rabbi-elazar-b-pedat»,«rabbi-shimon-b-yehudah»]
  exact ⟨1,by decide⟩
  omega

theorem no_prenatal_inference :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-shimon-b-eliyakim» = true ∧
     participant «rabbi-shimon-b-yehudah» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (∃ e, challenge «rabbi-shimon-b-eliyakim» e ∧ challenge «rabbi-yochanan-b-napacha» e) := by
  refine ⟨by decide, ?_⟩
  exact ⟨.early,(baraita_selects _).2.mpr rfl,Or.inr ⟨rfl,by simp [excluded,starts]⟩⟩

def retained (e : Entry) : List Nat → Nat
  | [] => 0
  | d :: ds => (if d < starts e then 1 else 0) + retained e ds

def young : List Nat → Nat
  | [] => 0
  | d :: ds => (if 1 ≤ d ∧ d < 8 then 1 else 0) + young ds

theorem lost_between (days : List Nat) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-shimon-b-eliyakim» = true ∧
     participant «rabbi-shimon-b-yehudah» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (retained .ordinary days = retained .early days + young days) := by
  refine ⟨by decide, ?_⟩
  induction days with
  | nil => rfl
  | cons d ds ih =>
    simp only [retained,young]
    (repeat' split) <;> simp only [starts] at * <;> omega

theorem prenatal_batch (e : Entry) (size : Nat) :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (retained e (List.replicate size 0) = size) := by
  refine ⟨by decide, ?_⟩
  induction size with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, retained, ih]
    cases e <;> simp [starts,Nat.add_comm]

end Talmud.PurchaseAge
