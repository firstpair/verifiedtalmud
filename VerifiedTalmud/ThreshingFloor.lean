import VerifiedTalmud.Catalog
/-! Zevachim 116b:7–12. DISPUTE: aggregate the twelve
contributions or distinguish the acquisitions. MODEL: natural number
amounts already expressed in comparable weight units where added.
No conversion rate between metals is assumed. -/
namespace Talmud.ThreshingFloor
open Catalog

def allocation (buyer seller : Person) (tribes each total : Nat) :=
  buyer=«king-david» ∧ seller=«araunah» ∧ tribes*each=total

def partition (speaker via : Person) (part whole : Nat) :=
  ((speaker=«rabi» ∧ via=«abba-yose-b-dostai») ∨ (speaker=«rabbi-elazar-b-shamua» ∧ via=«rabbi-elazar-b-shamua»)) ∧
  part=50 ∧ whole=600

theorem tribes (n : Nat) : allocation «king-david» «araunah» n 50 600 ↔ n=12 := by
  simp [allocation]
  omega

theorem share (s : Nat) : allocation «king-david» «araunah» 12 s 600 ↔ s=50 := by
  simp [allocation]
  omega

theorem difference (s a : Person) (p w : Nat) (r : partition s a p w) :
    w=p*12 ∧ w-p=550 ∧ p<w := by
  obtain ⟨_,rfl,rfl⟩ := r
  decide

theorem readings (p w : Nat) :
    partition «rabi» «abba-yose-b-dostai» p w ↔ partition «rabbi-elazar-b-shamua» «rabbi-elazar-b-shamua» p w := by
  simp [partition]

theorem noSinglePrice (price : Person → Person → Nat) (s a : Person) (p w : Nat)
    (h : partition s a p w) (hp : price «king-david» «araunah»=p) (hw : price «king-david» «araunah»=w) : False := by
  have lt := (difference _ _ _ _ h).2.2
  omega

theorem weights (silver gold : Nat)
    (h : (12*50)*silver=600*gold) : silver=gold := by omega

end Talmud.ThreshingFloor
