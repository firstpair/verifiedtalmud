import VerifiedTalmud.Catalog
/-! 24b:12. Count complete portions in log units. Totals agree exactly when the combined number of portions agrees. This does not treat the substances as interchangeable in ritual. Suppose a record gives both the total volume and the excess of water portions over wine portions. Those data uniquely fix both counts. -/
namespace Talmud.RavPairedLibations
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "תניא", "כוותיה", "דלוי", "תניא", "כוותיה", "דרב", "עבודות", "שזר", "חייב", "עליהם", "מיתה", "זריקת", "דם", "בין", "לפנים", "בין", "לפני", "ולפנים", "והמזה", "בחטאת", "העוף", "והממצה", "והמקטיר", "בעולת", "העוף", "והמנסך", "שלשה", "לוגין", "מים", "ושלשה", "לוגין", "יין"]

def total (water wine : Nat) := 3 * water + 3 * wine

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["דרב"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["תניא", "כוותיה", "דרב"] ∧
     (words.drop 29).take 6 = ["שלשה", "לוגין", "מים", "ושלשה", "לוגין", "יין"]) ∧
    (total a b = total c d ↔ a+b = c+d) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem consequence (a b c d k : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 28).take 7 = ["והמנסך", "שלשה", "לוגין", "מים", "ושלשה", "לוגין", "יין"]) ∧
    (total a b = total c d → a = b+k → c = d+k → a=c ∧ b=d) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

end Talmud.RavPairedLibations
