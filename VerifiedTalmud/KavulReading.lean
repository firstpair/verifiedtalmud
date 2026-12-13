import VerifiedTalmud.Catalog

namespace Talmud.KavulReading
open Catalog

/- SOURCE: Shabbat 57b:14–15.
MODELING: Treat Yannai’s two proposed readings as possible interpretations of the Mishnah. Under the cap reading preferred by Abbahu, the seal is forbidden all the more. Shimon ben Elazar’s permission concerns public wear of the cap under the hairnet. -/

def barred (question : Person) (capReading cap : Prop) :=
  question=«rabbi-yannai» ∧ (capReading ∨ ¬cap)
def publicWear (p : Person) (under : Prop) :=
  p=«rabbi-shimon-b-elazar» ∧ under

theorem which (c : Prop) : (barred «rabbi-yannai» True c ∧ ¬barred «rabbi-yannai» False c) ↔ c := by
  unfold barred; grind

theorem cap (r u : Prop) : (barred «rabbi-yannai» r True ∧ publicWear «rabbi-shimon-b-elazar» u) ↔ r ∧ u := by
  unfold barred publicWear; grind

end Talmud.KavulReading
