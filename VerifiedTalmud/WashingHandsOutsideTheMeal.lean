import VerifiedTalmud.Catalog
/-! 30a:4–5. One hand after a short absence; both if he spoke with another and lingered. The first flag marks re-entering to eat, the second a man known to be fastidious. Rav Ḥisda allows washing outside only to eat; Rav Naḥman bar Yitzḥak, known to be fastidious, washes outside even to drink. -/
namespace Talmud.WashingHandsOutsideTheMeal
open Catalog

def paragraph4 : List String := ["ת\"ר", "הלכה", "בסעודה", "אדם", "יוצא", "להשתין", "מים", "נוטל", "ידו", "אחת", "ונכנס", "דיבר", "עם", "חבירו", "והפליג", "נוטל", "שתי", "ידיו", "ונכנס", "וכשהוא", "נוטל", "לא", "יטול", "מבחוץ", "ויכנס", "מפני", "חשד", "אלא", "נכנס", "ויושב", "במקומו", "ונוטל", "שתי", "ידיו", "ומחזיר", "הטפיח", "על", "האורחין"]
def paragraph5 : List String := ["א\"ר", "חסדא", "לא", "אמרן", "אלא", "לשתות", "אבל", "לאכול", "נוטל", "מבחוץ", "ונכנס", "דמידע", "ידיע", "דאנינא", "דעתיה", "אמר", "רב", "נחמן", "בר", "יצחק", "ואנא", "אפילו", "לשתות", "נמי", "מידע", "ידעי", "דאנינא", "דעתאי"]

def words : List String := paragraph4 ++ paragraph5
abbrev hands (lingered : Bool) : Nat := if lingered then 2 else 1
abbrev outsideOk (toEat knownFastidious : Bool) := toEat || knownFastidious

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 39).take 3 = ["חסדא", "לא", "אמרן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 53).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 7).take 4 = ["נוטל", "ידו", "אחת", "ונכנס"]) ∧
    (hands false = 1 ∧ hands true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 58).take 4 = ["ואנא", "אפילו", "לשתות", "נמי"]) ∧
    (outsideOk true f = true ∧ outsideOk false true = true ∧ outsideOk false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WashingHandsOutsideTheMeal
