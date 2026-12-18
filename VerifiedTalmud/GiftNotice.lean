import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GiftNotice
open Catalog
set_option autoImplicit false

/-! Discoverability of the gift need not include its reward. -/
inductive Case where | radiance | bread | sabbath
def reported : Case → Option Person
  | .radiance => some «rabbi-hama-b-r-hanina»
  | _ => none
def apparent (c : Case) := c ≠ .bread
def rewardConcealed (c : Case) := c = .sabbath
def notice (known hidden : Prop) := ¬known ∨ hidden

def attribution6 : List String := ["א\"ר", "חמא", "ברבי", "חנינא", "הנותן", "מתנה", "לחברו", "אין", "צריך", "להודיעו", "שנאמר", "(שמות", "לד,", "כט)", "ומשה", "לא", "ידע", "כי", "קרן", "עור", "פניו"]
def attribution7 : List String := ["מיתיבי", "(שמות", "לא,", "יג)", "לדעת", "כי", "אני", "ה'", "מקדשכם", "אמר", "לו", "הקב\"ה", "למשה", "משה", "מתנה", "טובה", "יש", "לי", "בבית", "גנזי", "ושבת", "שמה", "ואני", "מבקש", "ליתנה", "לישראל", "לך", "והודיע", "אותם", "מכאן", "אמר", "רבן", "שמעון", "בן", "גמליאל", "הנותן", "פת", "לתינוק", "צריך", "להודיע", "לאמו"]
def attribution9 : List String := ["אמר", "מר", "מכאן", "אמר", "רשב\"ג", "הנותן", "פת", "לתינוק", "צריך", "להודיע", "לאמו", "מאי", "עביד", "ליה", "שייף", "ליה", "משחא", "ומלי", "ליה", "כוחלא", "והאידנא", "דחיישינן", "לכשפים", "מאי", "אמר", "רב", "פפא", "שייף", "ליה", "מאותו", "המין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((attribution6.drop 1).take 3 = ["חמא", "ברבי", "חנינא"]) else
  if p = «moses» then decide ((attribution7.drop 13).take 1 = ["משה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution7.drop 31).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rav-pappa» then decide ((attribution9.drop 25).take 2 = ["רב", "פפא"]) else
  false

theorem reconciliation (c : Case) :
    (participant «rabbi-hama-b-r-hanina» = true ∧
     participant «moses» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (¬notice (apparent c) (rewardConcealed c) ↔
    reported c = some «rabbi-hama-b-r-hanina») := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [notice,apparent,rewardConcealed,reported]

theorem residual (known hidden : Prop) :
    (participant «rabbi-hama-b-r-hanina» = true ∧
     participant «moses» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (known ∧ notice known hidden ↔ known ∧ hidden) := by
  refine ⟨by decide, ?_⟩
  unfold notice
  grind

theorem novelty (c : Case) :
    (participant «rabbi-hama-b-r-hanina» = true ∧
     participant «moses» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (apparent c ∧ notice (apparent c) (rewardConcealed c) ↔ c = .sabbath) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [apparent,notice,rewardConcealed]

theorem visible_insufficient :
    (participant «rabbi-hama-b-r-hanina» = true ∧
     participant «moses» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (¬∃ f : Prop → Prop, ∀ c,
      f (apparent c) ↔ notice (apparent c) (rewardConcealed c)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,k⟩
  have a := k .radiance
  have b := k .sabbath
  simp [apparent,notice,rewardConcealed] at a b
  contradiction

/-- The sign is intended to prompt an inquiry, not itself to
identify the giver without the child's account. -/
def indirect (mark asks child : Prop) := mark ∧ asks ∧ child
theorem channel (a b query answer : Prop) :
    (participant «rav-pappa» = true) ∧
    ((indirect a query answer ∧ ¬indirect b query answer) ↔
    a ∧ ¬b ∧ query ∧ answer) := by
  refine ⟨by decide, ?_⟩
  unfold indirect
  grind

end Talmud.GiftNotice
