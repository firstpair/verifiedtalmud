import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 37b:2-4. Ameimar answers Rav Ashi by distinguishing a normally concealed site from accidental exposure through a torn sleeve.
MODEL: Contrast the location reading with a hypothetical actual-visibility rule. Consider just this single criterion.
-/
namespace Talmud.UsualConcealment
open Catalog

def acceptable (v : Option Person) (usualHidden seen : Prop) :=
  if v=some «amemar» then usualHidden else ¬seen

theorem variance (h a b : Prop) :
    (acceptable (some «amemar») h a ↔ acceptable (some «amemar») h b) ∧ (¬(acceptable none h a ↔ acceptable none h b) ↔ ¬(a↔b)) := by
  simp [acceptable] <;> grind

theorem insufficient :
    ¬∃ f : Prop → Prop, ∀ h s, acceptable (some «amemar») h s ↔ f s := by
  rintro ⟨f,k⟩; have a:=k True True; have b:=k False True; simp [acceptable] at a b; grind

end Talmud.UsualConcealment
