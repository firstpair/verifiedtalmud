import VerifiedTalmud.Catalog
/-! 54b:2–3. Five concern a person (the day of death, the day of consolation, the depth of judgment, what is in another’s heart, how one will profit) and two concern kingdoms (when the Davidic kingdom returns and when the wicked kingdom ends): seven. The first opinion lists three: that a corpse rots, that the dead are forgotten, and that grain rots. Some add the circulation of coinage, making four. -/
namespace Talmud.SevenThingsConcealedAndThreeThatArose
open Catalog

def paragraph2 : List String := ["ת\"ר", "שבעה", "דברים", "מכוסים", "מבני", "אדם", "אלו", "הן", "יום", "המיתה", "ויום", "הנחמה", "ועומק", "הדין", "ואין", "אדם", "יודע", "מה", "בלבו", "של", "חבירו", "ואין", "אדם", "יודע", "במה", "משתכר", "ומלכות", "בית", "דוד", "מתי", "תחזור", "ומלכות", "חייבת", "מתי", "תכלה"]
def paragraph3 : List String := ["ת\"ר", "ג'", "דברים", "עלו", "במחשבה", "ליבראות", "ואם", "לא", "עלו", "דין", "הוא", "שיעלו", "על", "המת", "שיסריח", "ועל", "המת", "שישתכח", "מן", "הלב", "ועל", "התבואה", "שתרקב", "וי\"א", "על", "המטבע", "שיצא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev concealed (personal kingdoms : Nat) : Nat := personal + kingdoms
abbrev arisen (first extra : Nat) : Nat := first + extra

theorem textualCase (n : Nat) :
    ((words.drop 1).take 5 = ["שבעה", "דברים", "מכוסים", "מבני", "אדם"]) ∧
    (n = concealed 5 2 → n = 7) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

theorem consequence (n : Nat) :
    ((words.drop 55).take 3 = ["ועל", "התבואה", "שתרקב"]) ∧
    (n = arisen 3 1 → n = 4 ∧ arisen 3 0 = 3) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  exact ⟨rfl, rfl⟩

end Talmud.SevenThingsConcealedAndThreeThatArose
