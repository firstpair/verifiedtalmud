import VerifiedTalmud.Catalog
/-! 7a:4–5. Let lo and hi be the two prices in whole units. The passage speaks of paying an amount in between. A true flag means most of the egg emerged before the festival, even though it went back. -/
namespace Talmud.EggMostlyEmerged
open Catalog

def paragraph4 : List String := ["פשיטא", "מהו", "דתימא", "האי", "לאכילה", "קא", "בעי", "להו", "והאי", "דקאמר", "דדכרא", "משום", "דשמינן", "טפי", "למאי", "נפקא", "מינה", "למיתבא", "ליה", "ביני", "ביני", "קמ\"ל"]
def paragraph5 : List String := ["ואי", "בעית", "אימא", "מאי", "עם", "יציאתה", "נגמרה", "עם", "יציאת", "רובה", "נגמרה", "וכדרבי", "יוחנן", "דא\"ר", "יוחנן", "ביצה", "שיצאה", "רובה", "מערב", "יום", "טוב", "וחזרה", "מותרת", "לאכלה", "ביום", "טוב"]

def words : List String := paragraph4 ++ paragraph5
abbrev permitted (mostOutBefore : Bool) := mostOutBefore

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 2 = ["וכדרבי", "יוחנן"]) else
  false

theorem textualCase (lo hi : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 4 = ["למיתבא", "ליה", "ביני", "ביני"]) ∧
    (lo + 2 ≤ hi → lo < lo + 1 ∧ lo + 1 < hi) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 11 = ["ביצה", "שיצאה", "רובה", "מערב", "יום", "טוב", "וחזרה", "מותרת", "לאכלה", "ביום", "טוב"]) ∧
    (permitted m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EggMostlyEmerged
