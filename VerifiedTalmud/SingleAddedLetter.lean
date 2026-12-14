import VerifiedTalmud.Catalog

namespace Talmud.SingleAddedLetter
open Catalog

/- SOURCE: Shabbat 104b:6.
MODELING: Model the proposed analogy to Eliezer from one added thread to one added letter. Test the bridge separately from the cited exemption. -/

def weaving (p : Person) (thread : Prop) := p=Person.eliezer ∧ thread

def analogy (thread : Prop) (letter : Prop) (transfer : Prop) := transfer → (thread → letter)

def mishnah (letter : Prop) := ¬letter

theorem attributionCost (thread : Prop) (letter : Prop) (transfer : Prop) : weaving Person.eliezer thread → analogy thread letter transfer → mishnah letter → ¬transfer := by
  unfold weaving analogy mishnah at *
  grind

theorem whatDisagreementProves (thread : Prop) (letter : Prop) : weaving Person.eliezer thread → mishnah letter → ¬(thread → letter) ∧ (letter → thread) := by
  unfold weaving mishnah at *
  grind

end Talmud.SingleAddedLetter
