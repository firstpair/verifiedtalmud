import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 24a:10. Aḥa bar Yaakov gives two readings of Meir. One excludes air support and the other requires human construction.
MODEL: Test only these disputed grounds, with other conditions fixed.
-/
namespace Talmud.InflatedPartition
open Catalog

def passes (reader authority : Person) (airTest : Bool) (air made : Prop) :=
  reader=«rav-aha-b-yaakov» ∧ authority=«rabbi-meir» ∧ if airTest then ¬air else made

theorem wineskin (a m : Prop) :
    passes «rav-aha-b-yaakov» «rabbi-meir» false a m ∧ ¬passes «rav-aha-b-yaakov» «rabbi-meir» true a m ↔ a ∧ m := by
  simp [passes]; grind

theorem agreement (a m : Prop) :
    (passes «rav-aha-b-yaakov» «rabbi-meir» true a m ↔ passes «rav-aha-b-yaakov» «rabbi-meir» false a m) ↔ (a ↔ ¬m) := by
  simp [passes]; grind

end Talmud.InflatedPartition
