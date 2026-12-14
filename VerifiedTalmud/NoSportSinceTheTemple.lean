import VerifiedTalmud.Catalog
/-! 3b:9–10. The flags mark a verse that speaks of sport and one that holds for all time. The verse of weeping may refer to that day alone. The Rav Aḥa who speaks is not linked. The verse about Jerusalem denies forgetting, not sport, so the first flag is false. -/
namespace Talmud.NoSportSinceTheTemple
open Catalog

def paragraph9 : List String := ["א\"ל", "רב", "אחא", "לרב", "נחמן", "בר", "יצחק", "מיום", "שחרב", "בית", "המקדש", "אין", "שחוק", "להקב\"ה", "ומנלן", "דליכא", "שחוק", "אילימא", "מדכתיב", "(ישעיהו", "כב,", "יב)", "ויקרא", "ה'", "אלהים", "צבאות", "ביום", "ההוא", "לבכי", "ולמספד", "ולקרחה", "וגו'", "דלמא", "ההוא", "יומא", "ותו", "לא"]
def paragraph10 : List String := ["אלא", "דכתיב", "(תהלים", "קלז,", "ה)", "אם", "אשכחך", "ירושלם", "תשכח", "ימיני", "תדבק", "לשוני", "לחכי", "אם", "לא", "אזכרכי", "דלמא", "שכחה", "הוא", "דליכא", "אבל", "שחוק", "מיהא", "איכא", "אלא", "מהא", "(ישעיהו", "מב,", "יד)", "החשיתי", "מעולם", "אחריש", "אתאפק", "וגו'"]

def words : List String := paragraph9 ++ paragraph10
abbrev proved (aboutSport forAllTime : Bool) := aboutSport && forAllTime

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 3).take 4 = ["לרב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 32).take 5 = ["דלמא", "ההוא", "יומא", "ותו", "לא"]) ∧
    (proved s t = true ↔ (s = true ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 53).take 8 = ["דלמא", "שכחה", "הוא", "דליכא", "אבל", "שחוק", "מיהא", "איכא"]) ∧
    (proved false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.NoSportSinceTheTemple
