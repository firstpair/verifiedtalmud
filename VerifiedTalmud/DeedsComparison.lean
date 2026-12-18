import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DeedsComparison
open Catalog
set_option autoImplicit false

def ordering (p : Person) (c h y : Nat) := p=«rabi» ∧ (h<c ∧ ¬y<c)

def attribution20 : List String := ["והיינו", "דאמר", "רבי", "כמה", "גדולים", "מעשה", "חייא", "א\"ל", "ר\"ש", "ב\"ר", "אפילו", "ממך", "א\"ל", "אין", "א\"ל", "רבי", "ישמעאל", "ברבי", "יוסי", "אפילו", "מאבא", "א\"ל", "חס", "ושלום", "לא", "תהא", "כזאת", "בישראל"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((attribution20.drop 5).take 2 = ["מעשה", "חייא"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((attribution20.drop 8).take 2 = ["ר\"ש", "ב\"ר"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((attribution20.drop 15).take 4 = ["רבי", "ישמעאל", "ברבי", "יוסי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution20.drop 20).take 1 = ["מאבא"]) else
  false

theorem indirect (c h y : Nat) (a : ordering «rabi» c h y) : (participant «rabbi-chiyya» = true ∧
     participant «rabbi-shimon-b-rabbi» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (h<y ∧ h+1≤c) := by
  refine ⟨by decide, ?_⟩
  unfold ordering at *
  grind

theorem tie : (participant «rabbi-chiyya» = true ∧
     participant «rabbi-shimon-b-rabbi» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (ordering «rabi» 1 0 1 ∧ ordering «rabi» 1 0 2) := by
  refine ⟨by decide, ?_⟩
  unfold ordering at *
  grind

end Talmud.DeedsComparison
