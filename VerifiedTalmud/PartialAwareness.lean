import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PartialAwareness
open Catalog
set_option autoImplicit false

/-! DISPUTE intervening awareness. MODEL one threshold and two
parts, with all timing and other combining conditions held fixed. -/
def counted (voice : Option Person) (a b threshold : Nat) :=
  threshold ≤ a ∨ threshold ≤ b ∨
    voice = some «rabban-gamliel» ∧ threshold ≤ a+b

def attribution18 : List String := ["אמר", "רבינא", "כגון", "שהיתה", "לו", "ידיעה", "בינתיים", "ואליבא", "דרבן", "גמליאל", "דאמר", "אין", "ידיעה", "לחצי", "שיעור"]

def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((attribution18.drop 0).take 2 = ["אמר", "רבינא"]) else
  false

theorem divide (a b t : Nat) :
    (participant «ravina-unspecified» = true) ∧
    ((counted (some «rabban-gamliel») a b t ∧ ¬counted none a b t) ↔
    a < t ∧ b < t ∧ t ≤ a+b) := by
  refine ⟨by decide, ?_⟩
  simp [counted]
  omega

theorem equal_parts (n : Nat) :
    (participant «ravina-unspecified» = true) ∧
    ((counted (some «rabban-gamliel») n n (2*n) ∧ ¬counted none n n (2*n)) ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  rw [(divide n n (2*n)).2]
  omega

theorem split_range (t first : Nat) :
    (participant «ravina-unspecified» = true) ∧
    ((counted (some «rabban-gamliel») first (t-first) t ∧
      ¬counted none first (t-first) t) ↔ 0 < first ∧ first < t) := by
  refine ⟨by decide, ?_⟩
  rw [(divide first (t-first) t).2]
  omega

end Talmud.PartialAwareness
