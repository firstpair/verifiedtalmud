import VerifiedTalmud.Catalog
/-! 32b:15–18. In the exchange about avoiding embarrassment reported by Rabbi Yoḥanan in the name of Rabbi Shimon, the lamb conceals the sign. Split the visible goat case into voluntary choice and the prescribed offering for idolatry. The latter receives a separate atonement rationale. The reading of “hear” supports the Sages’ language rule. Compare Rabbi Yehuda HaNasi’s written-language requirement on 32b:19 while fixing comprehension. Leave untranslated recitation without comprehension aside. -/
namespace Talmud.VisibilityOfOfferingsAndHearingShema
open Catalog

def paragraph15 : List String := ["והאיכא", "חטאת", "נקבה", "עולה", "זכר", "התם", "מיכסיא", "באליה"]
def paragraph16 : List String := ["תינח", "כבשה", "שעירה", "מאי", "איכא", "למימר", "התם", "איהו", "דקא", "מיכסיף", "נפשיה", "דאיבעי", "ליה", "לאיתויי", "כבשה", "וקא", "מייתי", "שעירה"]
def paragraph17 : List String := ["חטאת", "דעבודת", "כוכבים", "דלא", "סגי", "דלאו", "שעירה", "מאי", "איכא", "למימר", "התם", "ניכסיף", "וניזיל", "כי", "היכי", "דנכפר", "ליה"]
def paragraph18 : List String := ["קרית", "שמע", "מנלן", "דכתיב", "(דברים", "ו,", "ד)", "שמע", "ישראל", "בכל", "לשון", "שאתה", "שומע"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
def context32bp13 : List String := ["גופא", "א\"ר", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "מפני", "מה", "תיקנו", "תפלה", "בלחש", "שלא", "לבייש", "את", "עוברי", "עבירה", "שהרי", "לא", "חלק", "הכתוב", "מקום", "בין", "חטאת", "לעולה"]
def context32bp19 : List String := ["תנו", "רבנן", "קרית", "שמע", "ככתבה", "דברי", "רבי", "וחכמים", "אומרים", "בכל", "לשון"]
def visibility (goat required : Bool) := (goat && !required, goat && required)
def language (original understood anyLanguage : Bool) :=
  if anyLanguage then understood else original
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context32bp13.drop 1).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((context32bp13.drop 4).take 4 = ["רבי", "שמעון", "בן", "יוחי"]) else
  if p = «rabi» then decide ((context32bp19.drop 5).take 2 = ["דברי", "רבי"]) else
  false

theorem textualCase (goat required : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 8 = ["והאיכא", "חטאת", "נקבה", "עולה", "זכר", "התם", "מיכסיא", "באליה"] ∧
     (words.drop 8).take 6 = ["תינח", "כבשה", "שעירה", "מאי", "איכא", "למימר"] ∧
     (words.drop 19).take 7 = ["דאיבעי", "ליה", "לאיתויי", "כבשה", "וקא", "מייתי", "שעירה"] ∧
     (words.drop 26).take 7 = ["חטאת", "דעבודת", "כוכבים", "דלא", "סגי", "דלאו", "שעירה"] ∧
     (words.drop 39).take 4 = ["כי", "היכי", "דנכפר", "ליה"]) ∧
    (((context32bp13.drop 13).take 5 = ["שלא", "לבייש", "את", "עוברי", "עבירה"]) ∧ (((visibility goat required).1 || (visibility goat required).2) = goat ∧ ((visibility goat required).1 && (visibility goat required).2) = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases goat <;> cases required <;> decide

theorem consequence (original : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 43).take 3 = ["קרית", "שמע", "מנלן"] ∧
     (words.drop 50).take 6 = ["שמע", "ישראל", "בכל", "לשון", "שאתה", "שומע"]) ∧
    (((context32bp19.drop 4).take 7 = ["ככתבה", "דברי", "רבי", "וחכמים", "אומרים", "בכל", "לשון"]) ∧ (language original true false ≠ language original true true ↔ original = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases original <;> decide

end Talmud.VisibilityOfOfferingsAndHearingShema
