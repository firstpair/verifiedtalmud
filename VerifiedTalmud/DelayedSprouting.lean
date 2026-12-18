import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DelayedSprouting
open Catalog
set_option autoImplicit false

/-! Times are ordered instants within or across days. The sixth-day
observation precedes Adam's prayer. Rain and sprouting may share a date. -/
structure History where
  ready : Nat
  observed : Nat
  prayer : Person → Nat
  rain : Nat
  sprout : Nat

def stages (h : History) (p : Person) :=
  h.ready < h.observed ∧ h.observed < h.prayer p ∧
  h.prayer p ≤ h.rain ∧ h.rain ≤ h.sprout

def attribution5 : List String := ["רב", "אסי", "רמי", "כתיב", "(בראשית", "א,", "יב)", "ותוצא", "הארץ", "דשא", "בתלת", "בשבתא", "וכתיב", "(בראשית", "ב,", "ה)", "וכל", "שיח", "השדה", "טרם", "יהיה", "בארץ", "במעלי", "שבתא", "מלמד", "שיצאו", "דשאים", "ועמדו", "על", "פתח", "קרקע", "עד", "שבא", "אדם", "הראשון", "ובקש", "עליהם", "רחמים", "וירדו", "גשמים", "וצמחו", "ללמדך", "שהקב\"ה", "מתאוה", "לתפלתן", "של", "צדיקים"]

def participant (p : Person) : Bool :=
  if p = «rav-assi» then decide ((attribution5.drop 0).take 2 = ["רב", "אסי"]) else
  false

theorem different_events (h : History) (k : stages h «adam») :
    (participant «rav-assi» = true) ∧
    (h.ready < h.observed ∧ h.observed < h.sprout ∧
      h.prayer «adam» ≤ h.sprout) := by
  refine ⟨by decide, ?_⟩
  unfold stages at k
  omega

theorem compatible_dates (a b c : Nat) :
    (participant «rav-assi» = true) ∧
    ((∃ h, stages h «adam» ∧ h.ready = a ∧ h.observed = b ∧ h.sprout = c) ↔
      a < b ∧ b < c) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨h,k,rfl,rfl,rfl⟩
    exact ⟨k.1,(different_events _ k).2.2.1⟩
  · rintro ⟨x,y⟩
    exact ⟨⟨a,b,fun _ => c,c,c⟩,⟨x,y,Nat.le_refl _,Nat.le_refl _⟩,rfl,rfl,rfl⟩

theorem delay_unfixed (a b n : Nat) (h : a < b) :
    (participant «rav-assi» = true) ∧
    (∃ h, stages h «adam» ∧ h.rain = h.prayer «adam» + n ∧ h.ready = a ∧
      h.observed = b) := by
  refine ⟨by decide, ?_⟩
  exact ⟨⟨a,b,fun _ => b+1,b+1+n,b+1+n⟩, by simp [stages,h]⟩

theorem unique_prayer_slot (h : History) (k : stages h «adam»)
    (g : h.sprout = h.observed + 1) :
    (participant «rav-assi» = true) ∧
    (h.prayer «adam» = h.sprout ∧ h.rain = h.sprout) := by
  refine ⟨by decide, ?_⟩
  unfold stages at k
  omega

end Talmud.DelayedSprouting
