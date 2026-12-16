import VerifiedTalmud.Catalog
/-! 95a:8–9. The disqualification for departure remains operative. On the first reading removal from the standing sanctuary during travel already counts as leaving. Hold other defects absent. Only bread travelling with the camp, without a separate departure from it, distinguishes the two interpretations. -/
namespace Talmud.TheShowbreadWhileTheCampTravels
open Catalog

def paragraph8 : List String := ["מאן", "דאמר", "נפסל", "דכתיב", "כאשר", "יחנו", "כן", "יסעו", "מה", "בחנייתו", "נפסל", "ביוצא", "אף", "בנסיעתו", "מיפסל", "ביוצא"]
def paragraph9 : List String := ["למאן", "דאמר", "אינו", "נפסל", "דכתיב", "(במדבר", "ב,", "יז)", "ונסע", "אהל", "מועד", "אף", "על", "פי", "שנסע", "אהל", "מועד", "הוא"]

def words : List String := paragraph8 ++ paragraph9
abbrev outside122 (retainsTent travelling leftCamp : Bool) := leftCamp || (travelling && !retainsTent)

theorem textualCase (l : Bool) :
    ((words.drop 4).take 4 = ["כאשר", "יחנו", "כן", "יסעו"] ∧
     (words.drop 8).take 8 = ["מה", "בחנייתו", "נפסל", "ביוצא", "אף", "בנסיעתו", "מיפסל", "ביוצא"]) ∧
    (outside122 false true l = true ∧ outside122 false false true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (t l : Bool) :
    ((words.drop 24).take 10 = ["ונסע", "אהל", "מועד", "אף", "על", "פי", "שנסע", "אהל", "מועד", "הוא"]) ∧
    (outside122 true t l ≠ outside122 false t l ↔ t = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

end Talmud.TheShowbreadWhileTheCampTravels
