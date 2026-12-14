import VerifiedTalmud.Catalog
/-! 13a:10–11. Kind 0 is action, kind 1 bare thought, other kinds thought evident from action; the value 2 is Torah law, 1 rabbinic law, 0 nothing. Action counts by Torah law, bare thought not even rabbinically, evident thought rabbinically. Shmuel asks Rav Huna; he cites “he shall slaughter the young bull”: the slaughter must be done knowingly for that animal. The flags mark intent to slaughter and slaughter for that animal. -/
namespace Talmud.MinorsThoughtAndUnawareSlaughter
open Catalog

def paragraph10 : List String := ["הכי", "קא", "מיבעיא", "ליה", "דאורייתא", "או", "דרבנן", "ופשיט", "יש", "להן", "מעשה", "ואפילו", "מדאורייתא", "אין", "להן", "מחשבה", "ואפי'", "מדרבנן", "מחשבתו", "ניכרת", "מתוך", "מעשיו", "מדאורייתא", "אין", "לו", "מדרבנן", "יש", "לו"]
def paragraph11 : List String := ["בעא", "מיניה", "שמואל", "מרב", "הונא", "מנין", "למתעסק", "בקדשים", "שהוא", "פסול", "שנאמר", "(ויקרא", "א,", "ה)", "ושחט", "את", "בן", "הבקר", "שתהא", "שחיטה", "לשם", "בן", "בקר", "אמר", "לו", "זו", "בידינו", "היא", "לעכב", "מנין", "(ת\"ל)", "(ויקרא", "יט,", "ה)", "לרצונכם", "תזבחוהו", "לדעתכם", "זבוחו:"]

def words : List String := paragraph10 ++ paragraph11
abbrev standing (kind : Nat) : Nat := if kind = 0 then 2 else if kind = 1 then 0 else 1
abbrev validSlaughter (intendsSlaughter forThatAnimal : Bool) := intendsSlaughter && forThatAnimal

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 28).take 3 = ["בעא", "מיניה", "שמואל"]) else
  if p = «rav-huna» then decide ((words.drop 31).take 3 = ["מרב", "הונא", "מנין"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 8).take 5 = ["יש", "להן", "מעשה", "ואפילו", "מדאורייתא"]) ∧
    (standing 0 = 2 ∧ standing 1 = 0 ∧ standing (k + 2) = 1) := by
  refine ⟨by decide, ?_⟩
  simp [standing] <;> omega

theorem consequence (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 46).take 5 = ["שתהא", "שחיטה", "לשם", "בן", "בקר"]) ∧
    (validSlaughter false f = false ∧ validSlaughter true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MinorsThoughtAndUnawareSlaughter
