import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExileBalance
open Catalog
set_option autoImplicit false

def remission (p : Person) (n r : Nat) := p=«cain» ∧ (n=2 ∧ r=1)

def attribution12 : List String := ["וא\"ר", "יהודה", "בריה", "דרבי", "חייא", "גלות", "מכפרת", "עון", "מחצה", "מעיקרא", "כתיב", "(בראשית", "ד,", "יד)", "והייתי", "נע", "ונד", "ולבסוף", "כתיב", "(בראשית", "ד,", "טז)", "וישב", "בארץ", "נוד"]

def participant (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((attribution12.drop 1).take 4 = ["יהודה", "בריה", "דרבי", "חייא"]) else
  if p = «rabbi-chiyya» then decide ((attribution12.drop 3).take 2 = ["דרבי", "חייא"]) else
  false

theorem half (n r : Nat) (x : remission «cain» n r) : (participant «yehudah-b-hiyya» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (n-r=r ∧ r<n) := by
  refine ⟨by decide, ?_⟩
  unfold remission at *
  grind

theorem scale (n r k : Nat) (x : remission «cain» n r) : (participant «yehudah-b-hiyya» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (k*n=k*r+k*r ∧ (k*r=0 ↔ k=0)) := by
  refine ⟨by decide, ?_⟩
  unfold remission at *
  grind

end Talmud.ExileBalance
