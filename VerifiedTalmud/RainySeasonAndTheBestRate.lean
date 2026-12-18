import VerifiedTalmud.Catalog
/-! 74b:1–2. Rava at 74a:16 introduces the difference. Hold other requirements for pricing manure fixed by e. The first opinion permits all seasons and the Rabbis exclude the rains. In the next clause compare the agreed price with the lowest later unit price. A lower unit price means more produce for the same payment. -/
namespace Talmud.RainySeasonAndTheBestRate
open Catalog

def paragraph1 : List String := ["ימות", "הגשמים", "איכא", "בינייהו:"]
def paragraph2 : List String := ["ופוסק", "עמו", "כשער", "הגבוה:"]

def words : List String := paragraph1 ++ paragraph2
def context74ap16 : List String := ["ופוסק", "עמו", "על", "הזבל", "כל", "ימות", "השנה", "חכמים", "היינו", "תנא", "קמא", "אמר", "רבא"]
abbrev price1992 (agreed market : Nat) := min agreed market
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context74ap16.drop 12).take 1 = ["רבא"]) else
  false

theorem textualCase (e r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["ימות", "הגשמים", "איכא", "בינייהו:"]) ∧
    (e ≠ (e && !r) ↔ e = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

theorem consequence (a m : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 4 = ["ופוסק", "עמו", "כשער", "הגבוה:"]) ∧
    (price1992 a m < a ↔ m < a) := by
  refine ⟨by decide, ?_⟩
  unfold price1992
  omega

end Talmud.RainySeasonAndTheBestRate
