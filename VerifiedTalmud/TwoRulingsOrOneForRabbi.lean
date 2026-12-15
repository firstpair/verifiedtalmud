import VerifiedTalmud.Catalog
/-! 56b:11. On the first reading the Sages gave one ruling on the womb (prohibiting) and another on the crop (permitting, as Rebbi): two rulings. The flags mark that the first reading is right and that the Sages followed Rebbi on the crop. On the second reading they did not follow Rebbi; the question stands unresolved (teiku), so the crop is permitted only on the first reading. -/
namespace Talmud.TwoRulingsOrOneForRabbi
open Catalog

def words : List String := ["איבעיא", "להו", "הורו", "בטרפחת", "לאיסורא", "כרבי", "בזפק", "להתירא", "או", "דילמא", "הורו", "בטרפחת", "להתירא", "כרבי", "בזפק", "אבל", "כרבי", "בזפק", "לא", "סבירא", "להו", "תיקו"]

abbrev rulingsInReading (womb crop : Nat) : Nat := womb + crop
abbrev cropPermitted (firstReading followsRabbi : Bool) : Bool := firstReading && followsRabbi

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 1 = ["כרבי"]) else
  false

theorem textualCase (w c : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 2).take 6 = ["הורו", "בטרפחת", "לאיסורא", "כרבי", "בזפק", "להתירא"]) ∧
    (w = 1 → c = 1 → rulingsInReading w c = 2) := by
  refine ⟨by decide, ?_⟩
  unfold rulingsInReading
  omega

theorem consequence (r f : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 15).take 7 = ["אבל", "כרבי", "בזפק", "לא", "סבירא", "להו", "תיקו"]) ∧
    (cropPermitted r f = true ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

end Talmud.TwoRulingsOrOneForRabbi
