import VerifiedTalmud.Catalog

namespace Talmud.CourtyardGates
open Catalog

/- SOURCE: Keritot 28b:2–3.
MODELING: Opposite gate directives for the student of Pinehas and the priest who honored himself. Test whether undifferentiated access can implement them. -/

def directives (p q : Person) (admitElishama : Prop) (admitIssachar : Prop) := p=«elishama-ben-pikai» ∧ q=«issachar-the-man-of-kfar-barkai» ∧ admitElishama ∧ ¬admitIssachar

def uniform (admitElishama : Prop) (admitIssachar : Prop) := (admitElishama ↔ admitIssachar)

theorem noUniformPolicy (admitElishama : Prop) (admitIssachar : Prop) : directives «elishama-ben-pikai» «issachar-the-man-of-kfar-barkai» admitElishama admitIssachar → ¬uniform admitElishama admitIssachar := by
  unfold directives uniform at *
  grind

theorem sufficiency (admitElishama : Prop) (admitIssachar : Prop) : ¬uniform admitElishama admitIssachar → (directives «elishama-ben-pikai» «issachar-the-man-of-kfar-barkai» admitElishama admitIssachar ↔ ¬admitIssachar) := by
  unfold directives uniform at *
  grind

end Talmud.CourtyardGates
