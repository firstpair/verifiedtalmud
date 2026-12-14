import VerifiedTalmud.Catalog
/-! 33a:7. The first flag marks that the animal’s soul has departed, the second that the meat was salted and rinsed very well. Only after it dies may it be eaten. The flags mark a ruling that distinguishes the two, a gentile, and waiting for the death. The baraita draws no distinction and permits both alike, against Rav Aḥa bar Yaakov, whose distinction is not modeled. -/
namespace Talmud.SaltedBeforeTheSoulDeparts
open Catalog

def words : List String := ["תניא", "דלא", "כרב", "אחא", "בר", "יעקב", "הרוצה", "לאכול", "מבהמה", "קודם", "שתצא", "נפשה", "חותך", "כזית", "בשר", "מבית", "השחיטה", "ומולחו", "יפה", "יפה", "ומדיחו", "יפה", "יפה", "וממתין", "לה", "עד", "שתצא", "נפשה", "ואוכלו", "אחד", "עובד", "כוכבים", "ואחד", "ישראל", "מותרין", "בו"]

abbrev mayEat (soulDeparted saltedAndRinsed : Bool) := soulDeparted && saltedAndRinsed
abbrev permittedTo (distinguishes gentile waited : Bool) := waited && !(distinguishes && gentile)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 2).take 4 = ["כרב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 23).take 6 = ["וממתין", "לה", "עד", "שתצא", "נפשה", "ואוכלו"]) ∧
    (mayEat true true = true ∧ mayEat false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 29).take 7 = ["אחד", "עובד", "כוכבים", "ואחד", "ישראל", "מותרין", "בו"]) ∧
    (permittedTo false g true = true ∧ permittedTo false g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SaltedBeforeTheSoulDeparts
