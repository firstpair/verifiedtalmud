import VerifiedTalmud.Catalog
/-! 13a:15–17. The arguments are half the damage (the animal is innocuous), the value of the owners’ meat and the value of the sacrificial portions. Payment is capped by the meat; the sacrificial portions go to the altar. Rabbi Abba teaches that nothing corresponding to the sacrificial portions is collected even from the meat: with half-damage 50, meat 30 and sacrificial portions 20 the payment is 30, not 50. -/
namespace Talmud.PeaceOfferingThatDamaged
open Catalog

def paragraph15 : List String := ["אמר", "רבי", "אבא", "שלמים", "שהזיקו", "גובה", "מבשרן", "ואינו", "גובה", "מאימוריהן"]
def paragraph16 : List String := ["פשיטא", "אימורין", "לגבוה", "סלקי"]
def paragraph17 : List String := ["לא", "צריכא", "לגובה", "מבשרן", "כנגד", "אימורים"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev collected (half meat sacrificial : Nat) : Nat := if half ≤ meat then half else meat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אבא"]) else
  false

theorem textualCase (h m s : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 3).take 7 = ["שלמים", "שהזיקו", "גובה", "מבשרן", "ואינו", "גובה", "מאימוריהן"]) ∧
    (collected h m s ≤ m) := by
  refine ⟨by decide, ?_⟩
  unfold collected
  split <;> omega

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 16).take 4 = ["לגובה", "מבשרן", "כנגד", "אימורים"]) ∧
    (collected 50 30 20 = 30 ∧ collected 10 30 20 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeaceOfferingThatDamaged
