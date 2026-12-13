import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 65b:5-7. Rabbi Akiva requires the full four hundred despite the husband’s proposed equal split. Abaye reads the inheritance as land.
MODEL: Model the nominal obligation before release. Generalize the equal division between brothers, without assuming immediate collection or a lien on movables.
-/
namespace Talmud.ContractAndShare
open Catalog

def covers (v : Person) (estate reserve : Nat) :=
  v=«rabbi-akiva» ∧ 400+reserve≤estate/2

theorem capital (e r : Nat) :
    covers «rabbi-akiva» e r ↔ 800+2*r≤e := by
  simp [covers]; omega

theorem proposal (p r : Nat) (h : p+r=800/2) (k : p=r) :
    400-p=200 ∧ ¬covers «rabbi-akiva» 800 r ∧ covers «rabbi-akiva» 1200 r := by
  simp [covers]; omega

end Talmud.ContractAndShare
