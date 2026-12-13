import VerifiedTalmud.Catalog

namespace Talmud.LoanIntroductions
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 5:5:5–6.
MODELING: Compare the mirror cases. Introduced means brought before the original lender. In the second case the Hebrew explicitly reads Israel, unlike the English repetition of Gentile. -/

def first (jewishLender : Prop) (introduced : Prop) (allowed : Prop) := ¬jewishLender → (allowed ↔ introduced)

def second (jewishLender : Prop) (introduced : Prop) (allowed : Prop) := jewishLender → (allowed ↔ ¬introduced)

theorem crossedOutcomes (jewishLender : Prop) (introduced : Prop) (allowed : Prop) : first jewishLender introduced allowed ∧ second jewishLender introduced allowed ↔ (¬(introduced ↔ jewishLender) ↔ allowed) := by
  unfold first second at *
  grind

theorem reconstructingLender (jewishLender : Prop) (introduced : Prop) (allowed : Prop) : first jewishLender introduced allowed → second jewishLender introduced allowed → allowed → introduced → ¬jewishLender := by
  unfold first second at *
  grind

end Talmud.LoanIntroductions
