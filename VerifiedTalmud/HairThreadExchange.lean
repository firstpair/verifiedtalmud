import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 6:5:2. The first report excludes exchange of hair between the two age groups in either direction.
MODEL: Use the English identification Ḥanan bar Immi for the difficult printed אנן כר׳ אימי. Consider only human hair and this age condition.
-/
namespace Talmud.HairThreadExchange
open Catalog

def compatible (v : Person) (wearer donor : Bool) :=
  v=«hanan-b-immi» ∧ ¬(wearer=true ∧ donor=false) ∧ ¬(wearer=false ∧ donor=true)

theorem chain (a b c : Bool) (h : compatible «hanan-b-immi» a b) (k : compatible «hanan-b-immi» b c) :
    compatible «hanan-b-immi» a c := by
  simp [compatible] at *; grind

theorem opposite (a b : Bool) :
    compatible «hanan-b-immi» a b ↔ ¬compatible «hanan-b-immi» a (!b) := by
  cases a <;> cases b <;> simp [compatible]

end Talmud.HairThreadExchange
