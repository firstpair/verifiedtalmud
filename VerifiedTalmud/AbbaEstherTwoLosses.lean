import VerifiedTalmud.Catalog
/-! 15a:14. The form with a prefixed conjunction in the comparison is a different token. Count only the two independent instances. The contrast precedes the doubled verb. The reference to the paternal home follows it and precedes the second loss. -/
namespace Talmud.AbbaEstherTwoLosses
open Catalog

def words : List String := ["לך", "כנוס", "את", "כל", "היהודים", "וגו'", "עד", "אשר", "לא", "כדת", "אמר", "רבי", "אבא", "שלא", "כדת", "היה", "שבכל", "יום", "ויום", "עד", "עכשיו", "באונס", "ועכשיו", "ברצון", "וכאשר", "אבדתי", "אבדתי", "כשם", "שאבדתי", "מבית", "אבא", "כך", "אובד", "ממך"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 25).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 12).take 1 = ["אבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 10).take 3 = ["אמר", "רבי", "אבא"] ∧
     (words.drop 24).take 3 = ["וכאשר", "אבדתי", "אבדתי"] ∧
     (words.drop 27).take 2 = ["כשם", "שאבדתי"]) ∧
    (hits = [25, 26]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 21).take 3 = ["באונס", "ועכשיו", "ברצון"] ∧
     (words.drop 29).take 2 = ["מבית", "אבא"] ∧
     (words.drop 31).take 3 = ["כך", "אובד", "ממך"]) ∧
    (23 < hits.headD 0 ∧ hits.getLast?.getD 0 < 29 ∧ 29 < 31) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbaEstherTwoLosses
