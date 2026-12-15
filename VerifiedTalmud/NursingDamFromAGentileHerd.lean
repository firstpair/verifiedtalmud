import VerifiedTalmud.Catalog
/-! 23b:8. Rabban Shimon ben Gamliel (the mishna’s רשב"ג, taken as rabban-shimon-b-gamliel-(ii), the Tanna of Usha) says there is no concern. The flag marks a nursing animal. If he saw first-time and experienced mothers nursing, he need not fear that young went to the wrong mother. The flags mark the two kinds; their mixture still raises no concern. -/
namespace Talmud.NursingDamFromAGentileHerd
open Catalog

def words : List String := ["מתני׳", "רשב\"ג", "אומר", "הלוקח", "בהמה", "מניקה", "מן", "העובד", "כוכבים", "אין", "חוששין", "שמא", "בנה", "של", "אחרת", "היה", "נכנס", "לתוך", "עדרו", "וראה", "את", "המבכירות", "מניקות", "ושאינן", "מבכירות", "מניקות", "אין", "חוששין", "שמא", "בנה", "של", "זו", "בא", "לו", "אצל", "זו", "או", "שמא", "בנה", "של", "זו", "בא", "לו", "אצל", "זו:"]

abbrev concern (p : Person) (nursing : Bool) : Bool := if p = «rabban-shimon-b-gamliel-(ii)» then false else nursing
abbrev mixed (firstTime other : Bool) : Bool := firstTime && other

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 1).take 10 = ["רשב\"ג", "אומר", "הלוקח", "בהמה", "מניקה", "מן", "העובד", "כוכבים", "אין", "חוששין"]) ∧
    (concern «rabban-shimon-b-gamliel-(ii)» n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 19).take 9 = ["וראה", "את", "המבכירות", "מניקות", "ושאינן", "מבכירות", "מניקות", "אין", "חוששין"]) ∧
    (mixed true o = o ∧ concern «rabban-shimon-b-gamliel-(ii)» (mixed true o) = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.NursingDamFromAGentileHerd
