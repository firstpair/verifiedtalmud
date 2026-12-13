import VerifiedTalmud.Catalog
/-! 33a:8. A scan of the whole report finds two instances of the doubled qualifier, each immediately after a different verb. The two people named Idi bar Avin are left unresolved. Both repeated phrases end before the waiting clause. Only then does the report give a common conclusion for the two groups. -/
namespace Talmud.TwoRepeatedQualifiers
open Catalog

def words : List String := ["מסייע", "ליה", "לרב", "אידי", "בר", "אבין", "דאמר", "רב", "אידי", "בר", "אבין", "אמר", "ר'", "יצחק", "בר", "אשיאן", "הרוצה", "שיבריא", "חותך", "כזית", "בשר", "מבית", "שחיטתה", "של", "בהמה", "ומולחו", "יפה", "יפה", "ומדיחו", "יפה", "יפה", "וממתין", "לה", "עד", "שתצא", "נפשה", "אחד", "עובד", "כוכבים", "ואחד", "ישראל", "מותרין", "בו:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 26).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


theorem textualCase  :
    ((words.drop 25).take 6 = ["ומולחו", "יפה", "יפה", "ומדיחו", "יפה", "יפה"] ∧
     (words.drop 31).take 2 = ["וממתין", "לה"]) ∧
    (hits = [25 + 1, 28 + 1]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 5 = ["וממתין", "לה", "עד", "שתצא", "נפשה"] ∧
     (words.drop 36).take 7 = ["אחד", "עובד", "כוכבים", "ואחד", "ישראל", "מותרין", "בו:"]) ∧
    (hits.all (fun i => i + 2 ≤ 31) = true ∧ 35 < (36 : Nat)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoRepeatedQualifiers
