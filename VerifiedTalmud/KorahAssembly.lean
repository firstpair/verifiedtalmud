import VerifiedTalmud.Catalog

namespace Talmud.KorahAssembly
open Catalog

/- SOURCE: Sanhedrin 109b:11.
MODELING: Akiva reads future exclusion. Eliezer invokes raising from the grave. Keep the interpretive bridge from raising to a share explicit. -/

def excluded (p : Person) (share : Prop) := p=Person.akiva ∧ ¬share

def restored (p : Person) (raised : Prop) := p=Person.eliezer ∧ raised

theorem disagreementPremise (raised : Prop) (share : Prop) : restored Person.eliezer raised → (raised → share) → ¬excluded Person.akiva share := by
  unfold excluded restored at *
  grind

theorem separateClaims (raised : Prop) (share : Prop) : excluded Person.akiva share ∧ restored Person.eliezer raised ↔ ¬(raised → share) := by
  unfold excluded restored at *
  grind

end Talmud.KorahAssembly
