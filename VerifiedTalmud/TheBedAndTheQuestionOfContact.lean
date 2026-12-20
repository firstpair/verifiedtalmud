import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5b:3–4, 5b:5–6, 5b:7–8, 5b:9–10, 5b:12. The earlier bed can participate in Ze’eiri’s chain only where the finding reaches back. Compare someone who touches that bed in the two cases. Assume the other conditions for contact. Ze’eiri supplies companions carrying her. Compare that sufficient case with counting any human agency in the uncertainty, including handling without carrying the bed. Take a human act, and assume the only live question is contact. Use Rav Hoshaya’s qualification about location in the reply. Set aside Rabban Shimon ben Gamliel’s suggestion to repeat the action. For an unresolved doubt arising through a person, the public and private settings give different results under Rav Hoshaya’s resolution. Test the specified route from bed or seat through the person to clothing. In the discussion of Avimi’s report the comparison is with her own contact. No other source of impurity is considered. -/
namespace Talmud.TheBedAndTheQuestionOfContact
open Catalog

def paragraph3 : List String := ["כיצד", "דיה", "שעתה", "וכו'", "למה", "לי", "למיתני", "היתה", "יושבת", "במטה", "ועסקה", "בטהרות", "ליתני", "היתה", "עסוקה", "בטהרות", "ופרשה", "וראתה"]
def paragraph4 : List String := ["הא", "קמ\"ל", "טעמא", "דדיה", "שעתה", "הא", "מעת", "לעת", "מטה", "נמי", "מטמיא", "מסייע", "ליה", "לזעירי", "דאמר", "זעירי", "מעת", "לעת", "שבנדה", "עושה", "משכב", "ומושב", "לטמא", "אדם", "לטמא", "בגדים"]
def paragraph5 : List String := ["מכדי", "האי", "מטה", "דבר", "שאין", "בו", "דעת", "לישאל", "הוא", "וכל", "דבר", "שאין", "בו", "דעת", "לישאל", "ספקו", "טהור", "תרגמה", "זעירי", "כשחברותיה", "נושאות", "אותה", "במטה", "דהויא", "ליה", "יד", "חברותיה"]
def paragraph6 : List String := ["והשתא", "דא\"ר", "יוחנן", "ספק", "טומאה", "הבאה", "בידי", "אדם", "נשאלין", "עליה", "אפי'", "בכלי", "מונח", "ע\"ג", "קרקע", "כמי", "שיש", "בו", "דעת", "לישאל", "אע\"פ", "שאין", "חברותיה", "נושאות", "אותה", "במטה"]
def paragraph7 : List String := ["גופא", "א\"ר", "יוחנן", "ספק", "טומאה", "הבאה", "בידי", "אדם", "נשאלים", "עליה", "אפי'", "בכלי", "המונח", "על", "גבי", "קרקע", "כמי", "שיש", "בו", "דעת", "לישאל"]
def paragraph8 : List String := ["מיתיבי", "היה", "מתעטף", "בטליתו", "וטהרות", "וטומאות", "בצדו", "וטהרות", "וטומאות", "למעלה", "מראשו", "ספק", "נגע", "ספק", "לא", "נגע", "טהור", "ואם", "אי", "אפשר", "אא\"כ", "נגע", "טמא"]
def paragraph9 : List String := ["רשב\"ג", "אומר", "אומרים", "לו", "שנה", "ושונה", "אמרו", "לו", "אין", "שונים", "בטהרות"]
def paragraph10 : List String := ["אמאי", "הא", "ספק", "טומאה", "הבאה", "בידי", "אדם", "הוא"]
def paragraph12 : List String := ["גופא", "אמר", "זעירי", "מעת", "לעת", "שבנדה", "עושה", "משכב", "ומושב", "לטמא", "אדם", "לטמא", "בגדים"]
def context5bp11 : List String := ["בר", "מיניה", "דההיא", "דתני", "רב", "הושעיא", "ברשות", "היחיד", "ספקו", "טמא", "ברשות", "הרבים", "טהור"]
def context5bp13 : List String := ["איני", "והא", "כי", "אתא", "אבימי", "מבי", "חוזאי", "אתא", "ואייתי", "מתניתא", "בידיה", "מעת", "לעת", "שבנדה", "משכבה", "ומושבה", "כמגעה", "מאי", "לאו", "מה", "מגעה", "לא", "מטמא", "אדם", "אף", "משכבה", "לא", "מטמא", "אדם"]
def context6ap1 : List String := ["כמגע", "עצמה", "מה", "מגע", "עצמה", "מטמא", "אדם", "לטמא", "בגדים", "אף", "משכבה", "ומושבה", "מטמא", "אדם", "לטמא", "בגדים"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph12

def reachesGarment (earlierContact extendsBack personTouch : Bool) :=
  earlierContact && extendsBack && personTouch
def mayAsk (carried agency : Bool) := carried || agency
def treatAsContact (certain privatePlace : Bool) := certain || privatePlace

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 32).take 2 = ["דאמר", "זעירי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 73).take 2 = ["יוחנן", "ספק"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 141).take 1 = ["רשב\"ג"]) else
  if p = «rav-hoshaya» then decide ((context5bp11.drop 4).take 2 = ["רב", "הושעיא"]) else
  if p = «avimi-bei-hozai» then decide ((context5bp13.drop 4).take 3 = ["אבימי", "מבי", "חוזאי"]) else
  false

theorem detail (b p : Bool) :
    (inPassage «zeiri» = true ∧
     (words.drop 4).take 6 = ["למה", "לי", "למיתני", "היתה", "יושבת", "במטה"] ∧
     (words.drop 23).take 6 = ["הא", "מעת", "לעת", "מטה", "נמי", "מטמיא"]) ∧
    (reachesGarment b true p ≠ reachesGarment b false p ↔ b = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

theorem agency (c a : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 63).take 4 = ["כשחברותיה", "נושאות", "אותה", "במטה"] ∧
     (words.drop 91).take 6 = ["אע\"פ", "שאין", "חברותיה", "נושאות", "אותה", "במטה"]) ∧
    (mayAsk c a ≠ c ↔ c = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem cloak (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 100).take 5 = ["ספק", "טומאה", "הבאה", "בידי", "אדם"] ∧
     (words.drop 129).take 12 = ["ספק", "נגע", "ספק", "לא", "נגע", "טהור", "ואם", "אי", "אפשר", "אא\"כ", "נגע", "טמא"]) ∧
    (treatAsContact true p ≠ treatAsContact false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem repeatAct (c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 143).take 4 = ["אומרים", "לו", "שנה", "ושונה"] ∧
     (words.drop 152).take 8 = ["אמאי", "הא", "ספק", "טומאה", "הבאה", "בידי", "אדם", "הוא"]) ∧
    (treatAsContact c true ≠ treatAsContact c false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem transmission (r p : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «avimi-bei-hozai» = true ∧
     (context6ap1.drop 2).take 7 = ["מה", "מגע", "עצמה", "מטמא", "אדם", "לטמא", "בגדים"] ∧
     (words.drop 166).take 7 = ["עושה", "משכב", "ומושב", "לטמא", "אדם", "לטמא", "בגדים"]) ∧
    (reachesGarment true r p = true ↔ r = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

end Talmud.TheBedAndTheQuestionOfContact
