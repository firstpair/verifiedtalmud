import VerifiedTalmud.Catalog
/-! 25b:9–10. The first flag marks that the temed has fermented, the second asks about purchase with tithe money (otherwise about invalidating a ritual bath). Before fermenting it is not wine: it may not be bought with tithe money and it invalidates the bath; once fermented the two rulings reverse. The first flag marks brothers who are partners in their inheritance, the second asks about the premium (kalbon) rather than animal tithe. The mishna makes the two obligations exclusive: partners pay the premium and are exempt from animal tithe, and brothers who have not divided as partners owe animal tithe. -/
namespace Talmud.TemedBeforeAndAfterFermenting
open Catalog

def paragraph9 : List String := ["מתני׳", "התמד", "עד", "שלא", "החמיץ", "אינו", "ניקח", "בכסף", "מעשר", "ופוסל", "את", "המקוה", "משהחמיץ", "ניקח", "בכסף", "מעשר", "ואינו", "פוסל", "את", "המקוה"]
def paragraph10 : List String := ["האחין", "השותפין", "כשחייבין", "בקלבון", "פטורין", "ממעשר", "בהמה", "כשחייבין", "במעשר", "בהמה", "פטורין", "מן", "הקלבון:"]

def words : List String := paragraph9 ++ paragraph10
abbrev temedAllowed (fermented forTithe : Bool) : Bool := if forTithe then fermented else !fermented
abbrev brothersOwe (partners forPremium : Bool) : Bool := if forPremium then partners else !partners

theorem textualCase (f : Bool) :
    ((words.drop 12).take 8 = ["משהחמיץ", "ניקח", "בכסף", "מעשר", "ואינו", "פוסל", "את", "המקוה"]) ∧
    (temedAllowed f true = f ∧ temedAllowed f false = !f ∧ temedAllowed true true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    ((words.drop 22).take 5 = ["כשחייבין", "בקלבון", "פטורין", "ממעשר", "בהמה"]) ∧
    (brothersOwe p true = !brothersOwe p false ∧ brothersOwe true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TemedBeforeAndAfterFermenting
