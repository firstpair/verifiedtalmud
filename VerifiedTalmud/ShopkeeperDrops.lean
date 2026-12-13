import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 87b:3-4. The baraita places Judah’s twilight exemption specifically with the shopkeeper.
MODEL: For shopkeepers, compare the earlier blanket exemption with the restricted reading. Count required drops across separate transactions.
-/
namespace Talmud.ShopkeeperDrops
open Catalog

def drops (v : Option Person) (total twilight : Nat) :=
  if v=some «rabbi-yehudah-b-ilai» then 3*(total-twilight) else 0

theorem equal (n t : Nat) (h : t≤n) :
    drops (some «rabbi-yehudah-b-ilai») n t=drops none n t ↔ n=t := by
  simp [drops]; omega

theorem recover (n a b : Nat) (h : a≤n) (k : b≤n) :
    drops (some «rabbi-yehudah-b-ilai») n a=drops (some «rabbi-yehudah-b-ilai») n b ↔ a=b := by
  simp [drops]; omega

end Talmud.ShopkeeperDrops
