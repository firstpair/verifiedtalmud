import VerifiedTalmud.Catalog
import VerifiedTalmud.CrossingTheMisuseBoundary
/-! 7b:6, 7b:8, 7b:9–11, 7b:12–13, 7b:14–15, 7b:16. Reish Lakish reports Rav Oshaya’s objection to Rabbi Akiva’s temporal distinction. Compare treating two slaughtered offerings as linked regardless of timing with linking them only when simultaneous. Assume linkage would prevent removal here. Use Ulla’s analogy of the altar’s bread as a conditional premise. If the portions must descend, linkage and applicability of that analogy cannot both be maintained. The rejoinder records silence. The second coordinate records exposure to the three consumption rules, assuming their other conditions. For offerings of the higher class it rises for both kinds of portion, while only the meat loses misuse liability. With ordinary sprinkling on a valid offering, neither portion loses liability. The altar portion alone acquires misuse liability while the consumption rules extend to both kinds of portion. Represent the stylistic answer by projecting onto misuse alone. After release, meat belonging to the priest gives the same wording under either assumption about permission to eat. In the lesser class only the altar portion changes misuse status, so there is no positive assertion about the owners’ meat to mirror. The next question leads to Rabbi Akiva’s case of meat taken out. -/
namespace Talmud.TheBloodRiteAcrossTwoClasses
open Catalog

def paragraph6 : List String := ["אילו", "הפריש", "שתי", "אשמות", "לאחריות", "ושחט", "את", "שניהן", "וקדם", "והעלה", "אימורין", "של", "אחד", "מהן", "קודם", "זריקה", "אי", "אתה", "מודה", "שאם", "עלו", "ירדו"]
def paragraph8 : List String := ["אישתיק", "אמר", "ר'", "יוחנן", "קצצתינון", "לרגלוהי", "דינוקא"]
def paragraph9 : List String := ["מתני׳", "(יש)", "מעשה", "דמים", "בקדשי", "קדשים", "להקל", "ולהחמיר", "ובקדשים", "קלים", "כולהו", "להחמיר"]
def paragraph10 : List String := ["כיצד", "קדשי", "קדשים", "לפני", "זריקת", "דמים", "מועלין", "באימוריהן", "ובבשר", "לאחר", "זריקת", "דמים", "מועלין", "באימוריהן", "ואין", "מועלין", "בבשר"]
def paragraph11 : List String := ["ועל", "זה", "ועל", "זה", "חייב", "משום", "פיגול", "נותר", "וטמא", "נמצא", "מעשה", "דמים", "בקדשי", "קדשים", "להקל", "ולהחמיר"]
def paragraph12 : List String := ["ובקדשים", "קלים", "כולן", "להחמיר", "כיצד", "קדשים", "קלים", "לפני", "זריקת", "דמים", "אין", "מועלין", "לא", "באימורין", "ולא", "בבשר", "לאחר", "זריקת", "דמים", "מועלין", "באימורין", "ואין", "מועלין", "בבשר"]
def paragraph13 : List String := ["על", "זה", "ועל", "זה", "חייבין", "עליו", "משום", "פיגול", "נותר", "וטמא", "נמצא", "מעשה", "דמים", "בקדשים", "קלים", "כולן", "להחמיר"]
def paragraph14 : List String := ["גמ׳", "קתני", "אין", "מועלין", "בבשר", "מעילה", "הוא", "דליכא", "הא", "איסורא", "איכא", "ואמאי", "הא", "ממונא", "דכהן", "הוא"]
def paragraph15 : List String := ["לא", "קשיא", "משום", "דנסיב", "רישא", "מועלין", "נסיב", "סיפא", "אין", "מועלין"]
def paragraph16 : List String := ["אימא", "סיפא", "בקדשים", "קלים", "כולהו", "להחמיר", "כיצד", "בשר", "קדשים", "קלים", "לפני", "זריקת", "דמים", "אין", "מועלין", "בהן", "ובאימוריהן", "ואין", "חייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא", "לאחר", "זריקת", "דמים", "מועלין", "באימוריהן", "ואין", "מועלין", "בבשר"]
def context7bp3 : List String := ["אמר", "ריש", "לקיש", "משום", "רב", "אושעיא", "תשובה", "גנובה", "השיבו", "רבי", "עקיבא", "לאותו", "תלמיד", "בבת", "אחת", "אין", "בזה", "אחר", "זה", "לא"]
def context7bp7 : List String := ["ואי", "ס\"ד", "חד", "גופא", "הוא", "אמאי", "אם", "עלו", "ירדו", "האמר", "עולא", "אימורי", "קדשים", "קלים", "שהעלן", "לפני", "זריקת", "דם", "לא", "ירדו", "נעשה", "לחמו", "של", "מזבח"]
def context7bp17 : List String := ["מעילה", "הוא", "דליכא", "הא", "איסורא", "איכא", "ואמאי", "הא", "ממונא", "דבעלים", "הוא"]
def context7bp18 : List String := ["אמר", "ר'", "חנינא", "ליוצאין", "ור\"ע", "היא"]
def words : List String := paragraph6 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16

open CrossingTheMisuseBoundary
def treatedTogether (simultaneous ignoreTime : Bool) := simultaneous || ignoreTime
def lowered (linked altarBread : Bool) := !(linked && altarBread)
def misuse (greater altar sprinkled : Bool) :=
  status greater sprinkled (!altar) altar
def consequences (greater altar sprinkled : Bool) :=
  (misuse greater altar sprinkled, sprinkled)
def wording (misappropriation _permitted : Bool) := !misappropriation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 2 = ["יוחנן", "קצצתינון"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context7bp3.drop 0).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rabbi-oshaya» then decide ((context7bp3.drop 3).take 3 = ["משום", "רב", "אושעיא"]) else
  if p = «rabbi-akiva» then decide ((context7bp3.drop 8).take 3 = ["השיבו", "רבי", "עקיבא"]) else
  if p = «ulla» then decide ((context7bp7.drop 9).take 2 = ["האמר", "עולא"]) else
  false

theorem guarantee (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context7bp3.drop 13).take 7 = ["בבת", "אחת", "אין", "בזה", "אחר", "זה", "לא"] ∧
     (context7bp7.drop 0).take 9 = ["ואי", "ס\"ד", "חד", "גופא", "הוא", "אמאי", "אם", "עלו", "ירדו"] ∧
     (words.drop 1).take 4 = ["הפריש", "שתי", "אשמות", "לאחריות"] ∧
     (words.drop 9).take 7 = ["והעלה", "אימורין", "של", "אחד", "מהן", "קודם", "זריקה"] ∧
     (words.drop 19).take 3 = ["שאם", "עלו", "ירדו"]) ∧
    (lowered (treatedTogether s false) true ≠ lowered (treatedTogether s true) true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem silence (l a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «ulla» = true ∧
     (context7bp7.drop 0).take 9 = ["ואי", "ס\"ד", "חד", "גופא", "הוא", "אמאי", "אם", "עלו", "ירדו"] ∧
     (context7bp7.drop 18).take 6 = ["לא", "ירדו", "נעשה", "לחמו", "של", "מזבח"] ∧
     (words.drop 22).take 7 = ["אישתיק", "אמר", "ר'", "יוחנן", "קצצתינון", "לרגלוהי", "דינוקא"]) ∧
    (lowered l a = true ↔ ¬ (l = true ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

theorem greater (a : Bool) :
    ((words.drop 31).take 6 = ["מעשה", "דמים", "בקדשי", "קדשים", "להקל", "ולהחמיר"] ∧
     (words.drop 53).take 5 = ["מועלין", "באימוריהן", "ואין", "מועלין", "בבשר"] ∧
     (words.drop 58).take 9 = ["ועל", "זה", "ועל", "זה", "חייב", "משום", "פיגול", "נותר", "וטמא"]) ∧
    (consequences true a false = (true,false) ∧ consequences true a true = (a,true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem lesser (a : Bool) :
    ((words.drop 81).take 9 = ["לפני", "זריקת", "דמים", "אין", "מועלין", "לא", "באימורין", "ולא", "בבשר"] ∧
     (words.drop 108).take 7 = ["נמצא", "מעשה", "דמים", "בקדשים", "קלים", "כולן", "להחמיר"]) ∧
    (consequences false a false = (false,false) ∧ consequences false a true = (a,true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem parallelPhrasing (p : Bool) :
    ((words.drop 120).take 6 = ["מעילה", "הוא", "דליכא", "הא", "איסורא", "איכא"] ∧
     (words.drop 133).take 8 = ["משום", "דנסיב", "רישא", "מועלין", "נסיב", "סיפא", "אין", "מועלין"]) ∧
    (wording (misuse true false true) p = true ∧ wording (misuse true false true) p = wording (misuse true false true) (!p)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem owners (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (context7bp17.drop 7).take 4 = ["הא", "ממונא", "דבעלים", "הוא"] ∧
     (context7bp18.drop 3).take 3 = ["ליוצאין", "ור\"ע", "היא"] ∧
     (words.drop 148).take 9 = ["בשר", "קדשים", "קלים", "לפני", "זריקת", "דמים", "אין", "מועלין", "בהן"] ∧
     (words.drop 165).take 8 = ["לאחר", "זריקת", "דמים", "מועלין", "באימוריהן", "ואין", "מועלין", "בבשר"]) ∧
    (misuse false a false ≠ misuse false a true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheBloodRiteAcrossTwoClasses
