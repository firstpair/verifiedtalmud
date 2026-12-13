import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 2:2:1–3.
MODEL: The sides of the leaning dispute are Boolean labels. Test
predictions from first/second office, without appointing a voting rule.
Leave the Arbelite as a variable and distinguish silence from assent.
-/

namespace Talmud.PairedRulings
open Catalog

def pair (position : Person → Bool) (first second : Person) (answer : Bool) :=
  position first = answer ∧ position second = !answer

theorem noOfficeRule (p : Person → Bool)
    (a : pair p «yose-b-yoezer» «yose-b-yochanan» false)
    (b : pair p «hillel» «shammai» true) :
    ¬ ∃ answer, pair p «yose-b-yoezer» «yose-b-yochanan» answer ∧
      pair p «hillel» «shammai» answer := by
  rintro ⟨v,h,k⟩
  have e := (a.1.symm.trans h.1).trans (k.1.symm.trans b.1)
  contradiction

theorem acrossPairs (p : Person → Bool)
    (a : pair p «yehudah-b-tabbai» «shimon-b-shetach» false)
    (b : pair p «shemaya-the-teacher» «avtalyon» true) :
    p «yehudah-b-tabbai» = p «avtalyon» ∧
    p «shimon-b-shetach» = p «shemaya-the-teacher» := by
  exact ⟨a.1.trans b.2.symm,a.2.trans b.1.symm⟩

def weight (vote : Bool) (first second : Nat) := if vote then first else second

theorem weightedMargin (p : Person → Bool) (x : Person) (u v : Nat)
    (a : pair p «yose-b-yoezer» «yose-b-yochanan» false)
    (b : pair p «yehoshua-b-perachya» x false)
    (c : pair p «yehudah-b-tabbai» «shimon-b-shetach» false)
    (d : pair p «shemaya-the-teacher» «avtalyon» true)
    (e : pair p «hillel» «shammai» true) :
    (2*(weight (p «yose-b-yoezer») u v + weight (p «yehoshua-b-perachya») u v +
      weight (p «yehudah-b-tabbai») u v + weight (p «shemaya-the-teacher») u v +
      weight (p «hillel») u v) > 5*(u+v)) ↔ v > u := by
  simp [a.1,b.1,c.1,d.1,e.1,weight]
  omega

theorem succession (p : Person → Bool)
    (h : pair p «hillel» «shammai» true)
    (agree : p «hillel» = p «menahem-colleague-of-hillel») :
    p «menahem-colleague-of-hillel» ≠ p «shammai» := by
  rw [← agree,h.1,h.2]
  decide

theorem silenceInsufficient :
    ∃ p : Person → Bool, pair p «hillel» «shammai» true ∧
      p «menahem-colleague-of-hillel» = p «shammai» := by
  exact ⟨fun x => decide (x = «hillel»),by unfold pair; decide⟩

end Talmud.PairedRulings
