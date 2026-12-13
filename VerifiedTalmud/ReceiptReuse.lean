import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 8:2:5. Judah treats the receipt and the debt instrument as useful after presentation.
MODEL: Count a mixed batch only under the report’s assumption of possible reuse. Liability is assessed item by item.
-/
namespace Talmud.ReceiptReuse
open Catalog

def remaining (v : Option Person) (n shown : Nat) :=
  if v=some «rabbi-yehudah-b-ilai» then n else n-shown

theorem difference (n k : Nat) (h : k≤n) :
    remaining (some «rabbi-yehudah-b-ilai») n k - remaining none n k=k := by
  simp [remaining]; omega

theorem combine (n m a b : Nat) (h : a≤n) (k : b≤m) :
    remaining (some «rabbi-yehudah-b-ilai») (n+m) (a+b) = remaining none n a + remaining none m b ↔ a=0 ∧ b=0 := by
  simp [remaining]; omega

end Talmud.ReceiptReuse
