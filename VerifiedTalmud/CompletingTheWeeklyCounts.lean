import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.DayAndNightImmersionSchedule
import VerifiedTalmud.ThirtyFiveImmersionsAndEightAndAHalfWeeks
/-! 30a:3, 30a:6, 30a:11, 30a:18, 30a:20–21. Remove the third week’s nights for Beit Hillel and add the seven nights of week five. Compare Beit Shammai after Rav Yirmeya of Difti’s single twilight addition. The difference between the totals is sixty. Measure the alternating part in half-weeks. Complete first the ninth week and then its pair. Five pairs are the least whole number covering seventeen half-weeks. With Rabbi Akiva’s requirement of seven observed days, only the final day of the first seven can complete the count. A single weekly occurrence is separately excluded from this listing. Use the text’s thresholds for considering each birth schedule, comparing Rabbi Yishmael’s delayed second threshold with the Sages’ equal thresholds. These are legal classifications in this passage. For the example of days 34 and 41, compare one additional day with a fresh seven-day count. The possibility that the earlier sighting did not start the count moves the later boundary from 42 to 48. -/
namespace Talmud.CompletingTheWeeklyCounts
open Catalog

def paragraph3 : List String := ["ולב\"ה", "דאמרי", "טבולת", "יום", "ארוך", "לא", "בעי", "טבילה", "ל\"ה", "מאי", "עבידתייהו"]
def paragraph6 : List String := ["איידי", "דתנא", "פלגא", "דשבוע", "מסיק", "ליה", "ואיידי", "דתנא", "שבוע", "טמא", "תנא", "נמי", "שבוע", "טהור"]
def paragraph11 : List String := ["שבועתא", "קמא", "דאתיא", "לקמן", "ליטבלה", "ביומא", "דילמא", "כל", "יומא", "ויומא", "שלימו", "לה", "ספורים", "דידה"]
def paragraph18 : List String := ["מתני׳", "המפלת", "ליום", "מ'", "אינה", "חוששת", "לולד", "ליום", "מ\"א", "תשב", "לזכר", "ולנקבה", "ולנדה"]
def paragraph20 : List String := ["גמ׳", "למה", "הוזכר", "זכר"]
def paragraph21 : List String := ["אי", "לימי", "טומאה", "הא", "קתני", "נקבה", "ואי", "לימי", "טהרה"]
def context30ap2 : List String := ["אמר", "רב", "ירמיה", "מדפתי", "כגון", "שבאת", "לפנינו", "בין", "השמשות", "דיהבינן", "לה", "טבילה", "יתירתא"]
def context30ap4 : List String := ["עשרים", "ותמניא", "כדאמרן", "הך", "שבוע", "ה'", "מטבלינן", "כל", "ליליא", "וליליא", "אימר", "סוף", "נדה", "היא"]
def context30ap5 : List String := ["י'", "שבועין", "למה", "לי", "בתמניא", "ופלגא", "סגי"]
def context30ap12 : List String := ["הא", "מני", "ר\"ע", "היא", "דאמר", "בעינן", "ספורים", "בפנינו"]
def context30ap13 : List String := ["סוף", "שבוע", "קמא", "ליטבלה", "חד", "בשבוע", "לא", "קמיירי"]
def context30ap19 : List String := ["רבי", "ישמעאל", "אומר", "יום", "מ\"א", "תשב", "לזכר", "ולנדה", "יום", "פ\"א", "תשב", "לזכר", "ולנקבה", "ולנדה", "שהזכר", "נגמר", "למ\"א", "והנקבה", "לפ\"א", "וחכ\"א", "אחד", "בריית", "הזכר", "ואחד", "בריית", "הנקבה", "זה", "וזה", "מ\"א"]
def context30bp1 : List String := ["הא", "קתני", "נדה"]
def context30bp2 : List String := ["שאם", "תראה", "יום", "ל\"ד", "ותחזור", "ותראה", "יום", "מ'", "ואחד", "תהא", "מקולקלת", "עד", "מ\"ח"]
def words : List String := paragraph3 ++ paragraph6 ++ paragraph11 ++ paragraph18 ++ paragraph20 ++ paragraph21

open DayAndNightImmersionSchedule ThirtyFiveImmersionsAndEightAndAHalfWeeks
def completePairs (halfWeeks : Nat) := (halfWeeks + 3) / 4
def schedules (day : Nat) (later : Bool) : Bool × Bool :=
  (decide (41 ≤ day), decide ((if later then 81 else 41) ≤ day))

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-of-difti» then decide ((context30ap2.drop 1).take 3 = ["רב", "ירמיה", "מדפתי"]) else
  if p = «rabbi-akiva» then decide ((context30ap12.drop 2).take 6 = ["ר\"ע", "היא", "דאמר", "בעינן", "ספורים", "בפנינו"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context30ap19.drop 0).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem fifth :
    (inPassage «rav-yirmeyah-of-difti» = true ∧
     (context30ap4.drop 0).take 3 = ["עשרים", "ותמניא", "כדאמרן"] ∧
     (words.drop 0).take 11 = ["ולב\"ה", "דאמרי", "טבולת", "יום", "ארוך", "לא", "בעי", "טבילה", "ל\"ה", "מאי", "עבידתייהו"]) ∧
    (hillelImmersions (initial false) (sessions false true) = 35 ∧ shammaiTotal 1 - hillelImmersions (initial false) (sessions false true) = 60) := by
  refine ⟨by decide, ?_⟩
  decide

theorem pairs (n : Nat) :
    ((context30ap5.drop 4).take 3 = ["בתמניא", "ופלגא", "סגי"] ∧
     (words.drop 11).take 6 = ["איידי", "דתנא", "פלגא", "דשבוע", "מסיק", "ליה"] ∧
     (words.drop 21).take 4 = ["תנא", "נמי", "שבוע", "טהור"]) ∧
    (completePairs 17 = 5 ∧ (17 ≤ 4*n ↔ completePairs 17 ≤ n) ∧ daysCovered 3 17 = 80) := by
  refine ⟨by decide, ?_⟩
  unfold completePairs daysCovered
  omega

theorem first (d : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (context30ap13.drop 4).take 4 = ["חד", "בשבוע", "לא", "קמיירי"] ∧
     (words.drop 25).take 6 = ["שבועתא", "קמא", "דאתיא", "לקמן", "ליטבלה", "ביומא"]) ∧
    (1 ≤ d → d ≤ 7 → (7 ≤ d ↔ d = 7)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem thresholds (d : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 41).take 11 = ["ליום", "מ'", "אינה", "חוששת", "לולד", "ליום", "מ\"א", "תשב", "לזכר", "ולנקבה", "ולנדה"]) ∧
    (schedules d true ≠ schedules d false ↔ 41 ≤ d ∧ d < 81) := by
  refine ⟨by decide, ?_⟩
  simp [schedules] <;> omega

theorem maleCase (n : Nat) :
    ((context30bp1.drop 0).take 3 = ["הא", "קתני", "נדה"] ∧
     (context30bp2.drop 9).take 4 = ["תהא", "מקולקלת", "עד", "מ\"ח"] ∧
     (words.drop 53).take 3 = ["למה", "הוזכר", "זכר"] ∧
     (words.drop 56).take 6 = ["אי", "לימי", "טומאה", "הא", "קתני", "נקבה"]) ∧
    (n = 34 → n+7 = 41 ∧ max (n+7+1) (n+7+7) = 48 ∧ (n+14)-(n+8) = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CompletingTheWeeklyCounts
