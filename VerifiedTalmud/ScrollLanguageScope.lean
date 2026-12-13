import VerifiedTalmud.Catalog

namespace Talmud.ScrollLanguageScope
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:9:1.
MODELING: Ordinary denotes the accepted Ashurit form. Treat Greek as Rabban Shimon ben Gamliel's one additional permission for books, excluding other languages. Nonbooks are tefillin or mezuzot. -/

def firstRule (scroll : Prop) (ordinary : Prop) := ordinary ∨ scroll

def greekRule (p : Person) (scroll : Prop) (ordinary : Prop) (greek : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (ordinary ∨ scroll ∧ greek)

theorem exactRestriction (scroll : Prop) (ordinary : Prop) (greek : Prop) : firstRule scroll ordinary ∧ ¬greekRule «rabban-shimon-b-gamliel-(ii)» scroll ordinary greek ↔ scroll ∧ ¬ordinary ∧ ¬greek := by
  unfold firstRule greekRule at *
  grind

theorem effectOfBookStatus (ordinary : Prop) (greek : Prop) : greekRule «rabban-shimon-b-gamliel-(ii)» True ordinary greek ∧ ¬greekRule «rabban-shimon-b-gamliel-(ii)» False ordinary greek ↔ greek ∧ ¬ordinary := by
  unfold greekRule at *
  grind

end Talmud.ScrollLanguageScope
