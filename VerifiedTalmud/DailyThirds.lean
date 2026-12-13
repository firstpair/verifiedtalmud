import VerifiedTalmud.Catalog

namespace Talmud.DailyThirds
open Catalog

/- SOURCE: Avodah Zarah 19b:1–2.
MODELING: Tanḥum’s equal thirds are applied to completed days rather than an unknown lifetime. Add arbitrary whole-day study blocks. -/

def balanced (p : Person) (scripture : Nat) (mishnah : Nat) (study : Nat) := p=«rabbi-tanchum-b-chanilai» ∧ scripture=mishnah ∧ mishnah=study

theorem aggregation (scripture : Nat) (mishnah : Nat) (study : Nat) (a : Nat) (b : Nat) (c : Nat) : balanced «rabbi-tanchum-b-chanilai» scripture mishnah study → balanced «rabbi-tanchum-b-chanilai» a b c → balanced «rabbi-tanchum-b-chanilai» (scripture+a) (mishnah+b) (study+c) := by
  unfold balanced at *
  grind

theorem prefixRecovery (scripture : Nat) (mishnah : Nat) (study : Nat) (a : Nat) (b : Nat) (c : Nat) : balanced «rabbi-tanchum-b-chanilai» (scripture+a) (mishnah+b) (study+c) → balanced «rabbi-tanchum-b-chanilai» a b c → balanced «rabbi-tanchum-b-chanilai» scripture mishnah study := by
  unfold balanced at *
  grind

end Talmud.DailyThirds
