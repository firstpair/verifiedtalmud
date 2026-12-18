import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.IraTeaching
open Catalog

/- SOURCE: Eruvin 63a:22.
MODELING: Hamnuna’s reconciliation places concealment during Ira’s life and public teaching afterward. Use the first later tick as the boundary. -/

def timeline (p : Person) (hidden : Nat) (publicTime : Nat) (boundary : Nat) := p=«ira-the-jairite» ∧ hidden<boundary ∧ boundary≤publicTime

def attribution22 : List String := ["רב", "המנונא", "רמי", "כתיב", "בלבי", "צפנתי", "אמרתך", "וכתיב", "(תהלים", "מ,", "י)", "בשרתי", "צדק", "בקהל", "רב", "לא", "קשיא", "כאן", "בזמן", "שעירא", "היאירי", "קיים", "כאן", "בזמן", "שאין", "עירא", "היאירי", "קיים"]

def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution22.drop 0).take 2 = ["רב", "המנונא"]) else
  false

theorem temporalSeparation (hidden : Nat) (publicTime : Nat) (boundary : Nat) : (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (timeline «ira-the-jairite» hidden publicTime boundary → hidden<publicTime) := by
  refine ⟨by decide, ?_⟩
  unfold timeline at *
  grind

theorem tightChronology (hidden : Nat) (boundary : Nat) : (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (timeline «ira-the-jairite» hidden (hidden+1) boundary ↔ boundary=hidden+1) := by
  refine ⟨by decide, ?_⟩
  unfold timeline at *
  grind

end Talmud.IraTeaching
