import VerifiedTalmud.Catalog
/-! 73a:6–8. The flags mark a slaughtered tereifa and sacred food. Avuha di-Shmuel: it imparts impurity to sacred food. The flags mark a limb purified by its mother’s slaughter and a limb forbidden to eat. If the slaughter purified it, it should be permitted to eat; holding both is inconsistent. -/
namespace Talmud.SlaughteredTereifaAndTheForeleg
open Catalog

def paragraph6 : List String := ["וחכמים", "אומרים", "מגע", "טרפה", "שחוטה:", "טרפה", "שחוטה", "מי", "מטמיא", "אין", "כדאבוה", "דשמואל", "דאמר", "אבוה", "דשמואל", "טרפה", "ששחטה", "מטמאה", "במוקדשין:"]
def paragraph7 : List String := ["מה", "מצינו", "בטרפה", "ששחיטתה", "מטהרתה", "אף", "שחיטת", "בהמה", "תטהר", "את", "העובר:"]
def paragraph8 : List String := ["תניא", "אמר", "להן", "רבי", "מאיר", "וכי", "מי", "טיהרו", "לאבר", "זה", "מידי", "נבלה", "שחיטת", "אמו", "א\"כ", "תתירנו", "באכילה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev impureForSacred (tereifaSlaughtered sacredFood : Bool) := tereifaSlaughtered && sacredFood
abbrev consistent (purifiedByMother forbiddenToEat : Bool) := !(purifiedByMother && forbiddenToEat)

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 13).take 2 = ["אבוה", "דשמואל"]) else
  if p = «rabbi-meir» then decide ((words.drop 33).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 3 = ["טרפה", "ששחטה", "מטמאה"]) ∧
    (impureForSacred true true = true ∧ impureForSacred t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 35).take 9 = ["וכי", "מי", "טיהרו", "לאבר", "זה", "מידי", "נבלה", "שחיטת", "אמו"]) ∧
    (consistent true true = false ∧ consistent false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SlaughteredTereifaAndTheForeleg
