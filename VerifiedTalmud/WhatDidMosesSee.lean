import VerifiedTalmud.Catalog
/-! 111a:11. The three flags are the three acts of the verse: he made haste, bowed his head, and prostrated himself. All three are stated. The first flag marks that Moses saw something in the proclamation, the second that he acted at once. The Gemara assumes his haste had a cause in what he saw. -/
namespace Talmud.WhatDidMosesSee
open Catalog

def words : List String := ["(שמות", "לד,", "ח)", "וימהר", "משה", "ויקוד", "ארצה", "וישתחו", "מה", "ראה", "משה"]

abbrev bowed (hasted bowedHead prostrated : Bool) : Bool := hasted && bowedHead && prostrated
abbrev caused (sawSomething acted : Bool) : Bool := acted && sawSomething

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 4).take 1 = ["משה"]) else
  false

theorem textualCase (h b p : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 3).take 5 = ["וימהר", "משה", "ויקוד", "ארצה", "וישתחו"]) ∧
    (bowed h b p = true ↔ h = true ∧ b = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> cases p <;> decide

theorem consequence (s a : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 8).take 3 = ["מה", "ראה", "משה"]) ∧
    (caused s a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.WhatDidMosesSee
