import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MiddlePetitions
open Catalog
set_option autoImplicit false

def petition (p : Person) (n i : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (3 < i ∧ i+3 ≤ n)

def attribution10 : List String := ["אמר", "רב", "יהודה", "לעולם", "אל", "ישאל", "אדם", "צרכיו", "לא", "בשלש", "ראשונות", "ולא", "בשלש", "אחרונות", "אלא", "באמצעיות", "דא\"ר", "חנינא", "ראשונות", "דומה", "לעבד", "שמסדר", "שבח", "לפני", "רבו", "אמצעיות", "דומה", "לעבד", "שמבקש", "פרס", "מרבו", "אחרונות", "דומה", "לעבד", "שקבל", "פרס", "מרבו", "ונפטר", "והולך", "לו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution10.drop 16).take 2 = ["דא\"ר", "חנינא"]) else
  false

theorem exists_middle (n : Nat) : (participant «rabbi-chanina-b-chama» = true) ∧
    ((∃ i, petition «rav-yehudah-b-yechezkel» n i) ↔ 7 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold petition at *
  constructor
  · grind
  · intro h
    exact ⟨4, by grind⟩

theorem from_end (n i : Nat) (h : petition «rav-yehudah-b-yechezkel» n i) : (participant «rabbi-chanina-b-chama» = true) ∧
    (petition «rav-yehudah-b-yechezkel» n (n+1-i) ∧ i-4 ≤ n-7) := by
  refine ⟨by decide, ?_⟩
  unfold petition at *
  grind

end Talmud.MiddlePetitions
