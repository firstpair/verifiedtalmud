import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.WhenProhibitedIntentTakesEffect
/-! 4b:1–3, 4b:4–6, 4b:7–9, 4b:10. Contrast persistence after an impaired rite with ordinary release. The preceding burnt-offering suggestion predicts no change in either case. Take the suggested distinction seriously as a countermodel. The overnight case blocks release, while the intention case might allow it. They agree until the actual rite. Represent release and imposition as separate powers of the rite. For initially liable meat the missing internal distinction is available exactly when release works. Yes, if the defective rite can release but cannot impose. This leaves open how to date Rabbi Yehoshua’s period of permission. The subsequent exchange between Bar Kappara and his nephew Bar Pedat raises the stage of slaughter. -/
namespace Talmud.CrossingTheMisuseBoundary
open Catalog

def paragraph1 : List String := ["ועוד", "דקתני", "סיפא", "לן", "דמה", "אע\"פ", "שחזר", "וזרקו", "מועלין", "בו"]
def paragraph2 : List String := ["אי", "אמרת", "בשלמא", "בחטאת", "שפיר"]
def paragraph3 : List String := ["אלא", "אי", "אמרת", "בעולה", "צריכא", "למימר"]
def paragraph4 : List String := ["סיפא", "ודאי", "מסייע", "ליה", "רישא", "מאי", "הואיל", "ומסייע", "ליה", "סיפא", "מסייע", "ליה", "נמי", "רישא"]
def paragraph5 : List String := ["סיפא", "(לאו)", "ודאי", "מסייע", "ליה", "מ\"ש", "הלנה", "דקעביד", "בידים", "לא", "מהני", "זריקה", "לאפוקי", "מידי", "מעילה"]
def paragraph6 : List String := ["מחשבה", "לא", "קא", "עביד", "בידים", "מהני", "ליה", "זריקה", "לאפוקי", "מידי", "מעילה"]
def paragraph7 : List String := ["לימא", "הא", "מסייע", "ליה", "הפיגול", "בקדשי", "קדשים", "מועלין", "בו", "לאו", "אף", "על", "גב", "דזרק", "ומסייע", "ליה", "לא", "דלא", "זרק"]
def paragraph8 : List String := ["אבל", "זרק", "מאי", "הכי", "נמי", "דאין", "מועלין", "בו", "אמאי", "קתני", "סיפא", "בקדשים", "קלים", "אין", "מועלין", "בו"]
def paragraph9 : List String := ["ליפלוג", "ברישא", "וליתני", "לפני", "זריקה", "מועלין", "בו", "לאחר", "זריקה", "אין", "מועלין", "בו", "ההוא", "ודאי", "מסייע", "ליה"]
def paragraph10 : List String := ["לימא", "הואיל", "ומסייע", "ליה", "סיפא", "מסייע", "ליה", "נמי", "רישא", "קדשים", "קלים", "פסיקא", "ליה", "הכא", "לא", "פסיקא", "ליה"]
def context4bp11 : List String := ["כלל", "אמר", "רבי", "יהושע", "כל", "שהיתה", "לה", "שעת", "היתר", "לכהנים", "אין", "מועלין", "בה", "וכל", "שלא", "היתה", "לה", "שעת", "היתר", "לכהנים", "מועלין", "בה"]
def context4bp14 : List String := ["אמר", "ליה", "בר", "קפרא", "לבר", "פדת", "בן", "אחותי", "ראה", "מה", "אתה", "שואלני", "למחר", "בבית", "המדרש", "היתר", "שחיטה", "שנינו"]
def context4ap10 : List String := ["אלא", "לעולם", "דזריק", "וכי", "תניא", "ההיא", "בעולה", "אי", "בעולה", "פשיטא", "דגבוה", "היא", "כולה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10

def status (initial applied releases imposes : Bool) :=
  if initial then !(applied && releases) else applied && imposes
def remains (applied releases : Bool) :=
  WhenProhibitedIntentTakesEffect.persists false applied (!releases)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context4bp11.drop 1).take 3 = ["אמר", "רבי", "יהושע"]) else
  if p = «bar-kappara» then decide ((context4bp14.drop 0).take 4 = ["אמר", "ליה", "בר", "קפרא"]) else
  if p = «bar-pedat-nephew-of-bar-kappara» then decide ((context4bp14.drop 4).take 4 = ["לבר", "פדת", "בן", "אחותי"]) else
  false

theorem overnight (a : Bool) :
    ((context4ap10.drop 10).take 3 = ["דגבוה", "היא", "כולה"] ∧
     (words.drop 3).take 7 = ["לן", "דמה", "אע\"פ", "שחזר", "וזרקו", "מועלין", "בו"] ∧
     (words.drop 10).take 5 = ["אי", "אמרת", "בשלמא", "בחטאת", "שפיר"] ∧
     (words.drop 15).take 6 = ["אלא", "אי", "אמרת", "בעולה", "צריכא", "למימר"]) ∧
    (WhenProhibitedIntentTakesEffect.persists a true true ≠ WhenProhibitedIntentTakesEffect.persists a true false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem differentDefects (s : Bool) :
    ((words.drop 27).take 8 = ["הואיל", "ומסייע", "ליה", "סיפא", "מסייע", "ליה", "נמי", "רישא"] ∧
     (words.drop 41).take 6 = ["הלנה", "דקעביד", "בידים", "לא", "מהני", "זריקה"] ∧
     (words.drop 50).take 8 = ["מחשבה", "לא", "קא", "עביד", "בידים", "מהני", "ליה", "זריקה"]) ∧
    (remains s false ≠ remains s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem internalDivision (r i : Bool) :
    ((words.drop 66).take 4 = ["בקדשי", "קדשים", "מועלין", "בו"] ∧
     (words.drop 80).take 8 = ["אבל", "זרק", "מאי", "הכי", "נמי", "דאין", "מועלין", "בו"] ∧
     (words.drop 98).take 10 = ["וליתני", "לפני", "זריקה", "מועלין", "בו", "לאחר", "זריקה", "אין", "מועלין", "בו"]) ∧
    (status true false r i ≠ status true true r i ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

theorem fixedContrast (s : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «bar-pedat-nephew-of-bar-kappara» = true ∧
     (context4bp11.drop 4).take 9 = ["כל", "שהיתה", "לה", "שעת", "היתר", "לכהנים", "אין", "מועלין", "בה"] ∧
     (context4bp14.drop 15).take 3 = ["היתר", "שחיטה", "שנינו"] ∧
     (words.drop 121).take 8 = ["קדשים", "קלים", "פסיקא", "ליה", "הכא", "לא", "פסיקא", "ליה"]) ∧
    (status false s true false = false ∧ status true s true false = remains s true ∧ (status true s true false = true ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CrossingTheMisuseBoundary
