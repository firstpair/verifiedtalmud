import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 4:5:3. Akiva follows initial third-ripeness while the Sages charge the increase.
MODEL: Acquisition follows the first third in the previous owner’s possession. Integer amounts track the assessment base only.
-/
namespace Talmud.LaterGrowth
open Catalog

def base (v : Option Person) (bought harvested : Nat) :=
  if v=some «rabbi-akiva» then 0 else harvested-bought

theorem immediate (b h : Nat) (g : b≤h) :
    base (some «rabbi-akiva») b h = base none b h ↔ b=h := by
  simp [base]; omega

theorem split (b m h : Nat) (x : b≤m) (y : m≤h) :
    base none b h-base (some «rabbi-akiva») b h = base none b m + base none m h := by
  simp [base]; omega

end Talmud.LaterGrowth
