import VerifiedTalmud.Catalog
/-! 25a:1, 25a:3–5, 25a:6–8, 25a:9–10, 25a:11–12, 25a:13–14, 25a:15. Rabbi Yonatan’s illustration contrasts airspace with touching a wall. If only some seeds touch, the rule including every seed reaches strictly more than contact alone. Hold the presence of an impurity source fixed. For earthenware in this setting the seal blocks access. The restrictive reading of “its interior” defeats the proposed extension to other vessels. Count the base rule, the verbal analogy, the exclusion of other vessels and the exclusion of an interior inside another interior. The final exclusion has a slot even after the first three uses. For the proposed reverse analogy distinguish exterior contact from airspace. With the qualifying outside contact fixed, the other vessels remain susceptible under either seal condition. Restrict to unfinished receptacles and simple flat implements. The first flag indicates wood rather than metal. In either form changing the material reverses the result. Distinguish finishing work from still needing a cavity of the intended capacity. For the cited three-log cavity intended to hold a kav of four log, some capacity is present but the test is not met. The continuation distinguishes further hammering or an incomplete body from a missing cover alone. The latter does not defeat the stated test. -/
namespace Talmud.InteriorsAndUnfinishedVessels
open Catalog

def paragraph1 : List String := ["ואפילו", "מלא", "חרדל"]
def paragraph3 : List String := ["אמר", "קרא", "(במדבר", "יט,", "טו)", "וכל", "כלי", "פתוח", "אשר", "אין", "צמיד", "פתיל", "עליו", "איזהו", "כלי", "שטומאתו", "קודמת", "לפתחו", "הוי", "אומר", "זה", "כלי", "חרס", "וכי", "אין", "צמיד", "פתיל", "עליו", "הוא", "דטמא", "הא", "יש", "צמיד", "פתיל", "עליו", "טהור"]
def paragraph4 : List String := ["ויהיו", "כל", "הכלים", "מיטמאין", "מאוירן", "מק\"ו", "ומה", "כלי", "חרס", "שאין", "מיטמא", "מגבו", "מיטמא", "מאוירו", "כל", "הכלים", "שמיטמאין", "מגבן", "אינו", "דין", "שמיטמאין", "מאוירן"]
def paragraph5 : List String := ["אמר", "קרא", "תוכו", "תוכו", "של", "זה", "ולא", "תוכו", "של", "אחר"]
def paragraph6 : List String := ["והני", "תוכו", "הא", "דרשינהו"]
def paragraph7 : List String := ["ארבעה", "תוכו", "כתיבי", "(ויקרא", "יא,", "לג)", "תוכו", "תוך", "תוכו", "תוך"]
def paragraph8 : List String := ["חד", "לגופיה", "וחד", "לג\"ש", "וחד", "תוכו", "של", "זה", "ולא", "תוכו", "של", "אחר", "וחד", "תוכו", "ולא", "תוך", "תוכו", "ואפילו", "כלי", "שטף"]
def paragraph9 : List String := ["ולא", "יהו", "כל", "הכלים", "מיטמאין", "מגבן", "אלא", "מתוכן", "ובנגיעה", "מק\"ו", "ומה", "כלי", "חרס", "שמיטמא", "מאוירו", "אינו", "מיטמא", "מגבו", "כל", "הכלים", "שאין", "מיטמאין", "מאוירן", "אינו", "דין", "שאין", "מיטמאין", "מגבן"]
def paragraph10 : List String := ["אמר", "קרא", "(במדבר", "יט,", "טו)", "וכל", "כלי", "פתוח", "אשר", "אין", "צמיד", "פתיל", "עליו", "טמא", "הוא", "האי", "הוא", "דכי", "אין", "צמיד", "פתיל", "עליו", "טמא", "הא", "יש", "צמיד", "פתיל", "עליו", "טהור", "הא", "כל", "הכלים", "בין", "שיש", "צמיד", "פתיל", "עליהם", "בין", "שאין", "צמיד", "פתיל", "עליהם", "מיטמאין:"]
def paragraph11 : List String := ["מתני׳", "טהור", "בכלי", "עץ", "טמא", "בכלי", "מתכות", "טהור", "בכלי", "מתכות", "טמא", "בכלי", "עץ:"]
def paragraph12 : List String := ["גמ׳", "תנו", "רבנן", "גולמי", "כלי", "עץ", "טמאין", "פשוטיהן", "טהורין", "גולמי", "כלי", "מתכות", "טהורין", "פשוטיהן", "טמאין", "נמצא", "טהור", "בכלי", "עץ", "טמא", "בכלי", "מתכות", "טהור", "בכלי", "מתכות", "טמא", "בכלי", "עץ"]
def paragraph13 : List String := ["ואלו", "הן", "גולמי", "כלי", "עץ", "כל", "שעתיד", "לשוף", "לשבץ", "לגרר", "לכרכב", "להטיח", "בטונס", "מחוסר", "כן", "או", "אוגן", "או", "אוזן", "טמא", "מחוסר", "חטיטה", "טהור"]
def paragraph14 : List String := ["מחוסר", "חטיטה", "פשיטא", "לא", "צריכא", "דחק", "קפיזא", "בקבא"]
def paragraph15 : List String := ["ואלו", "הן", "גולמי", "כלי", "מתכות", "כל", "שעתיד"]

def words : List String := paragraph1 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
def context24bp14 : List String := ["והתם", "מנלן", "אמר", "רבי", "יונתן", "התורה", "העידה", "על", "כלי", "חרס"]
def context25bp1 : List String := ["לשוף", "לשבץ", "לגרר", "לכרכר", "להקיש", "בקורנס", "מחוסר", "כן", "או", "אוגן", "או", "אוזן", "טהור", "מחוסר", "כסוי", "טמא"]
def touchedOnly (touching inside : Nat) := min touching inside
def byAir (earthen openTop : Bool) := earthen && openTop
def byOutside (earthen _covered : Bool) := !earthen
def susceptible (wood unfinished : Bool) := wood == unfinished
def hollowed (done intended : Nat) := decide (intended ≤ done)
def metalReady (finishingLeft _lidMissing : Bool) := !finishingLeft
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((context24bp14.drop 3).take 2 = ["רבי", "יונתן"]) else
  false

theorem mustard (touch total : Nat) :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 0).take 3 = ["ואפילו", "מלא", "חרדל"]) ∧
    (touch < total → touchedOnly touch total < total) := by
  refine ⟨by decide, ?_⟩
  unfold touchedOnly; omega

theorem airspace (o : Bool) :
    ((words.drop 33).take 6 = ["הא", "יש", "צמיד", "פתיל", "עליו", "טהור"] ∧
     (words.drop 39).take 5 = ["ויהיו", "כל", "הכלים", "מיטמאין", "מאוירן"] ∧
     (words.drop 64).take 7 = ["תוכו", "של", "זה", "ולא", "תוכו", "של", "אחר"]) ∧
    (byAir true o ≠ byAir false o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem wordCount  :
    ((words.drop 71).take 4 = ["והני", "תוכו", "הא", "דרשינהו"] ∧
     (words.drop 75).take 3 = ["ארבעה", "תוכו", "כתיבי"] ∧
     (words.drop 85).take 17 = ["חד", "לגופיה", "וחד", "לג\"ש", "וחד", "תוכו", "של", "זה", "ולא", "תוכו", "של", "אחר", "וחד", "תוכו", "ולא", "תוך", "תוכו"]) ∧
    ((4 : Nat) - (1+1+1) = 1 ∧ 1+1+1+1 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem outside (c : Bool) :
    ((words.drop 105).take 6 = ["ולא", "יהו", "כל", "הכלים", "מיטמאין", "מגבן"] ∧
     (words.drop 162).take 14 = ["הא", "כל", "הכלים", "בין", "שיש", "צמיד", "פתיל", "עליהם", "בין", "שאין", "צמיד", "פתיל", "עליהם", "מיטמאין:"]) ∧
    (byOutside false c = true ∧ byOutside true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem materials (f : Bool) :
    ((words.drop 177).take 6 = ["טהור", "בכלי", "עץ", "טמא", "בכלי", "מתכות"] ∧
     (words.drop 192).take 6 = ["גולמי", "כלי", "עץ", "טמאין", "פשוטיהן", "טהורין"] ∧
     (words.drop 198).take 6 = ["גולמי", "כלי", "מתכות", "טהורין", "פשוטיהן", "טמאין"]) ∧
    ((susceptible true f = true ↔ f = true) ∧ susceptible true f ≠ susceptible false f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem wooden  :
    ((words.drop 237).take 3 = ["מחוסר", "חטיטה", "טהור"] ∧
     (words.drop 245).take 3 = ["דחק", "קפיזא", "בקבא"]) ∧
    (hollowed 3 4 = false ∧ hollowed 4 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem metal (lid : Bool) :
    ((words.drop 248).take 7 = ["ואלו", "הן", "גולמי", "כלי", "מתכות", "כל", "שעתיד"]) ∧
    (((context25bp1.drop 4).take 12 = ["להקיש", "בקורנס", "מחוסר", "כן", "או", "אוגן", "או", "אוזן", "טהור", "מחוסר", "כסוי", "טמא"]) ∧ (metalReady false lid = true ∧ metalReady true lid = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases lid <;> decide

end Talmud.InteriorsAndUnfinishedVessels
