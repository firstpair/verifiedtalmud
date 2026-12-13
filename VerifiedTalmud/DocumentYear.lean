import VerifiedTalmud.NewYear
import VerifiedTalmud.Catalog

namespace Talmud.DocumentYear
open Catalog
set_option autoImplicit false

open NewYear

/- Restrict to dates during one reign. The year component alone can
   reveal predating but never orders dates inside one regnal year. -/
def tooEarly (reader : Person) (accession written loan : Date) :=
  reader = «rav-chisda» ∧ regnalYear accession written < regnalYear accession loan

theorem comparison (a w l : Date) (ha : a.cycle ≤ w.cycle) :
    tooEarly «rav-chisda» a w l ↔ w.cycle < l.cycle := by
  simp [tooEarly,regnalYear,year]
  omega

theorem origin_invariant (a b w l : Date) (ha : a.cycle ≤ w.cycle) (hb : b.cycle ≤ w.cycle) :
    tooEarly «rav-chisda» a w l ↔ tooEarly «rav-chisda» b w l := by
  rw [comparison _ _ _ ha,comparison _ _ _ hb]

theorem boundary (c : Nat) :
    let adar : Date := { cycle := c, month := 12, day := 29 }
    let nisan : Date := { cycle := c+1, month := 1, day := 1 }
    let second : Date := { cycle := c+1, month := 1, day := 2 }
    tooEarly «rav-chisda» adar adar nisan ∧ ¬tooEarly «rav-chisda» adar nisan second := by
  simp [tooEarly,regnalYear,year]

end Talmud.DocumentYear
