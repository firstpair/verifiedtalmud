import VerifiedTalmud.Catalog
import VerifiedTalmud.OralAndInscribedLanguages
/-! 32b:3–5, 32b:9, 32b:12, 32b:25. The warning and seclusion motivate the procedure. For the explanation of a negative outcome distinguish acting knowingly and freely. Either mistake or coercion removes their conjunction. Compare the first wording ascribed to Rabbi Shimon with Rabbi Yoḥanan’s report about avoiding embarrassment. An unqualified instruction to speak aloud differs exactly in the private case. Keep private fault out of the public rule. The correction to distress supplies a distinct purpose, asking others to pray. Reuse the two language regimes of the mishna. A local restriction fixes the result for this passage under either default, given the competing inference from the word hear. -/
namespace Talmud.CommunicationPrivacyAndTheShema
open Catalog

def paragraph3 : List String := ["תנו", "רבנן", "משמיעין", "אותה", "בכל", "לשון", "שהיא", "שומעת", "על", "מה", "היא", "שותה", "ובמה", "היא", "שותה", "על", "מה", "נטמאת", "ובמה", "היא", "נטמאת"]
def paragraph4 : List String := ["על", "מה", "היא", "שותה", "על", "עסקי", "קינוי", "וסתירה", "ובמה", "היא", "שותה", "במקידה", "של", "חרש"]
def paragraph5 : List String := ["על", "מה", "נטמאת", "על", "עסקי", "שחוק", "וילדות", "ובמה", "היא", "נטמאת", "בשוגג", "או", "במזיד", "באונס", "[או]", "ברצון", "וכל", "כך", "למה", "שלא", "להוציא", "לעז", "על", "מים", "המרים"]
def paragraph9 : List String := ["תניא", "רשב\"י", "אומר", "אדם", "אומר", "שבחו", "בקול", "נמוך", "וגנותו", "בקול", "רם"]
def paragraph12 : List String := ["לא", "תימא", "גנותו", "אלא", "אימא", "צערו", "כדתניא", "(ויקרא", "יג,", "מה)", "וטמא", "טמא", "יקרא", "צריך", "להודיע", "צערו", "לרבים", "ורבים", "מבקשים", "עליו", "רחמים", "וכל", "מי", "שאירע", "בו", "דבר", "צריך", "להודיע", "לרבים", "ורבים", "מבקשים", "עליו", "רחמים"]
def paragraph25 : List String := ["לימא", "קסבר", "רבי"]
def context32bp11 : List String := ["וגנותו", "בקול", "רם", "והאמר", "רבי", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "מפני", "מה", "תקנו", "תפלה", "בלחש", "כדי", "שלא", "לבייש", "את", "עוברי", "עבירה", "שהרי", "לא", "חלק", "הכתוב", "מקום", "בין", "חטאת", "לעולה"]
def context32bp19 : List String := ["תנו", "רבנן", "קרית", "שמע", "ככתבה", "דברי", "רבי", "וחכמים", "אומרים", "בכל", "לשון"]
def context33ap1 : List String := ["כל", "התורה", "בכל", "לשון", "נאמרה", "דאי", "סלקא", "דעתך", "בלשון", "הקודש", "נאמרה", "והיו", "דכתב", "רחמנא", "למה", "לי"]
def context33ap2 : List String := ["איצטריך", "משום", "דכתיב", "שמע"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph9 ++ paragraph12 ++ paragraph25

open OralAndInscribedLanguages
def audible (need privateFault : Bool) := need && !privateFault

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 61).take 2 = ["רשב\"י", "אומר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context32bp11.drop 3).take 3 = ["והאמר", "רבי", "יוחנן"]) else
  if p = «rabi» then decide ((words.drop 104).take 3 = ["לימא", "קסבר", "רבי"]) else
  false

theorem conditionsExplained (knows willing : Bool) :
    ((words.drop 2).take 6 = ["משמיעין", "אותה", "בכל", "לשון", "שהיא", "שומעת"] ∧
     (words.drop 25).take 4 = ["על", "עסקי", "קינוי", "וסתירה"] ∧
     (words.drop 45).take 6 = ["בשוגג", "או", "במזיד", "באונס", "[או]", "ברצון"]) ∧
    ((knows && willing) = false ↔ knows = false ∨ willing = false) := by
  refine ⟨by decide, ?_⟩
  cases knows <;> cases willing <;> decide

theorem initialReading (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context32bp11.drop 16).take 6 = ["כדי", "שלא", "לבייש", "את", "עוברי", "עבירה"] ∧
     (words.drop 63).take 8 = ["אדם", "אומר", "שבחו", "בקול", "נמוך", "וגנותו", "בקול", "רם"]) ∧
    (audible true f ≠ true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem correctedSubject (n : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context32bp11.drop 16).take 6 = ["כדי", "שלא", "לבייש", "את", "עוברי", "עבירה"] ∧
     (words.drop 71).take 6 = ["לא", "תימא", "גנותו", "אלא", "אימא", "צערו"] ∧
     (words.drop 88).take 4 = ["ורבים", "מבקשים", "עליו", "רחמים"]) ∧
    (audible n false ≠ audible n true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem forceOfTheException (d h : Bool) :
    (inPassage «rabi» = true ∧
     (context32bp19.drop 2).take 3 = ["קרית", "שמע", "ככתבה"] ∧
     (context33ap1.drop 0).take 5 = ["כל", "התורה", "בכל", "לשון", "נאמרה"] ∧
     (context33ap2.drop 0).take 4 = ["איצטריך", "משום", "דכתיב", "שמע"] ∧
     (words.drop 104).take 3 = ["לימא", "קסבר", "רבי"]) ∧
    ((usable d h && h) = usable true h) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

end Talmud.CommunicationPrivacyAndTheShema
