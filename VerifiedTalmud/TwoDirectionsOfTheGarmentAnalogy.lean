import VerifiedTalmud.Catalog
/-! 64a:4, 64a:12–13. Apply the paired garment and leather expressions to the technique required of goat hair. Dropping either requirement changes the class exactly on the corresponding boundary. After the objection to the simple comparison, use the verbal analogy to add horse or cow tail hair subject to the same production conditions. -/
namespace Talmud.TwoDirectionsOfTheGarmentAnalogy
open Catalog

def paragraph4 : List String := ["הרי", "הוא", "אומר", "במת", "(במדבר", "לא,", "כ)", "וכל", "כלי", "עור", "וכל", "מעשה", "עזים", "וגו'", "תתחטאו", "לרבות", "הקילקלי", "ואת", "החבק"]
def paragraph12 : List String := ["ואין", "לי", "אלא", "בשרץ", "בטומאת", "מת", "מניין"]
def paragraph13 : List String := ["ודין", "הוא", "טימא", "במת", "וטימא", "בשרץ", "מה", "כשטימא", "בשרץ", "עשה", "דבר", "הבא", "מזנב", "הסוס", "ומזנב", "הפרה", "כמעשה", "עזים", "אף", "כשטימא", "במת", "עשה", "דבר", "הבא", "מזנב", "הסוס", "ומזנב", "הפרה", "כמעשה", "עזים"]
def context64ap3 : List String := ["תנו", "רבנן", "(ויקרא", "יא,", "לב)", "שק", "אין", "לי", "אלא", "שק", "מניין", "לרבות", "את", "הקילקלי", "ואת", "החבק", "ת\"ל", "או", "שק", "יכול", "שאני", "מרבה", "את", "החבלים", "ואת", "המשיחות", "ת\"ל", "שק", "מה", "שק", "טווי", "ואריג", "אף", "כל", "טווי", "ואריג"]
def context64ap7 : List String := ["נאמר", "(ויקרא", "יא,", "לב)", "בגד", "ועור", "בשרץ", "ונאמר", "(במדבר", "לא,", "כ)", "בגד", "ועור", "במת", "מה", "בגד", "ועור", "האמור", "בשרץ", "לא", "טימא", "אלא", "טווי", "ואריג", "אף", "בגד", "ועור", "האמור", "במת", "לא", "טימא", "אלא", "טווי", "ואריג"]
def context64ap14 : List String := ["הן", "אם", "הרבה", "בטומאת", "ערב", "שהיא", "מרובה", "נרבה", "בטומאת", "שבעה", "שהיא", "מועטת"]
def context64ap15 : List String := ["תלמוד", "לומר", "בגד", "ועור", "בגד", "ועור", "לגזירה", "שוה", "נאמר", "בגד", "ועור", "בשרץ", "ונאמר", "בגד", "ועור", "במת", "מה", "בגד", "ועור", "האמור", "בשרץ", "עשה", "דבר", "הבא", "מזנב", "הסוס", "ומזנב", "הפרה", "כמעשה", "עזים", "אף", "בגד", "ועור", "האמור", "במת", "עשה", "דבר", "הבא", "מזנב", "הסוס", "ומזנב", "הפרה", "כמעשה", "עזים"]
def words : List String := paragraph4 ++ paragraph12 ++ paragraph13

def admitted (goat tail woven spun : Bool) := (goat || tail) && woven && spun

theorem techniqueRestriction (w s : Bool) :
    ((context64ap3.drop 28).take 8 = ["מה", "שק", "טווי", "ואריג", "אף", "כל", "טווי", "ואריג"] ∧
     (context64ap7.drop 24).take 10 = ["אף", "בגד", "ועור", "האמור", "במת", "לא", "טימא", "אלא", "טווי", "ואריג"] ∧
     (words.drop 10).take 3 = ["וכל", "מעשה", "עזים"] ∧
     (words.drop 15).take 4 = ["לרבות", "הקילקלי", "ואת", "החבק"]) ∧
    (admitted true false w s ≠ w ↔ w = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem furtherMaterials (g w s : Bool) :
    ((context64ap14.drop 0).take 12 = ["הן", "אם", "הרבה", "בטומאת", "ערב", "שהיא", "מרובה", "נרבה", "בטומאת", "שבעה", "שהיא", "מועטת"] ∧
     (context64ap15.drop 2).take 6 = ["בגד", "ועור", "בגד", "ועור", "לגזירה", "שוה"] ∧
     (words.drop 23).take 3 = ["בטומאת", "מת", "מניין"] ∧
     (words.drop 35).take 9 = ["עשה", "דבר", "הבא", "מזנב", "הסוס", "ומזנב", "הפרה", "כמעשה", "עזים"]) ∧
    (admitted g true w s ≠ admitted g false w s ↔ g = false ∧ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases w <;> cases s <;> decide

end Talmud.TwoDirectionsOfTheGarmentAnalogy
