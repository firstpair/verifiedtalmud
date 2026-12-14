import VerifiedTalmud.Catalog
/-! 75b:6–7. The flags mark the slaughter of the mother and the fetus’s own slaughter. Rav Asi told Rabbi Zeira the ruling is right and Rabbi Yoḥanan said so too: either slaughter permits it. Rav Asi of the Land of Israel is taken as rabbi-assi. The flags mark an objection and silence. Reish Lakish waited for Rabbi Yoḥanan to retract and stayed silent, so no dispute is on record. -/
namespace Talmud.FourSimanimAndSilentReishLakish
open Catalog

def paragraph6 : List String := ["כי", "סליק", "ר'", "זירא", "אשכחיה", "לרב", "אסי", "דיתיב", "וקאמר", "ליה", "להא", "שמעתא", "א\"ל", "יישר", "וכן", "אמר", "ר'", "יוחנן", "מכלל", "דפליג", "עליה", "ר\"ש", "בן", "לקיש"]
def paragraph7 : List String := ["משהא", "הוה", "שהי", "ליה", "ושתיק", "ליה", "ואיכא", "דאמרי", "משתא", "הוה", "שתי", "ושתיק", "ליה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev fit (motherSlaughter ownSlaughter : Bool) := motherSlaughter || ownSlaughter
abbrev knownDispute (objected silent : Bool) := objected && !silent

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 1 = ["זירא"]) else
  if p = «rabbi-assi» then decide ((words.drop 5).take 2 = ["לרב", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 2 = ["יוחנן", "מכלל"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 2 = ["בן", "לקיש"]) else
  false

theorem textualCase (m o : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 3 = ["יישר", "וכן", "אמר"]) ∧
    (fit m true = true ∧ fit true o = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 6 = ["משהא", "הוה", "שהי", "ליה", "ושתיק", "ליה"]) ∧
    (knownDispute o true = false ∧ knownDispute true false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.FourSimanimAndSilentReishLakish
