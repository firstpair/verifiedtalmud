import VerifiedTalmud.Catalog
/-! 27a:15. Abaye distinguishes the derivations of the peruta limit. Record only which phrase each uses for price. This leaves the other phrase open for a different teaching. At 27a:16 Rabbi Yoḥanan in the name of Rabbi Shimon ben Yoḥai excludes property inaccessible to everyone. Even sufficient value and loss to its owner do not suffice. -/
namespace Talmud.TheSparePhraseForLostProperty
open Catalog

def words : List String := ["ולמאן", "דנפקא", "ליה", "מומצאתה", "האי", "אשר", "תאבד", "מאי", "עביד", "ליה"]

def context27ap11 : List String := ["תנו", "רבנן", "(דברים", "כב,", "ג)", "אשר", "תאבד", "פרט", "לאבידה", "שאין", "בה", "שוה", "פרוטה", "רבי", "יהודה", "אומר", "ומצאתה", "פרט", "לאבידה", "שאין", "בה", "שוה", "פרוטה"]
def context27ap12 : List String := ["מאי", "בינייהו", "אמר", "אביי", "משמעות", "דורשין", "איכא", "בינייהו", "מר", "נפקא", "ליה", "מאשר", "תאבד", "ומר", "נפקא", "ליה", "מומצאתה"]
def context27ap16 : List String := ["מבעי", "ליה", "לכדרבי", "יוחנן", "דאמר", "רבי", "יוחנן", "משום", "ר\"ש", "בן", "יוחאי", "מניין", "לאבידה", "ששטפה", "נהר", "שהיא", "מותרת", "שנאמר", "כן", "תעשה", "לכל", "אבדת", "אחיך", "אשר", "תאבד", "ממנו", "ומצאתה", "מי", "שאבודה", "הימנו", "ומצויה", "אצל", "כל", "אדם", "יצתה", "זו", "שאבודה", "הימנו", "ואינה", "מצויה", "אצל", "כל", "אדם"]
inductive Phrase where
  | lost | found
  deriving DecidableEq
def priceWord (judah : Bool) : Phrase := if judah then .found else .lost
def covered (enough lost available : Bool) := enough && lost && available
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context27ap11.drop 13).take 4 = ["רבי", "יהודה", "אומר", "ומצאתה"]) else
  if p = «abaye» then decide ((context27ap12.drop 2).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context27ap16.drop 4).take 3 = ["דאמר", "רבי", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((context27ap16.drop 7).take 4 = ["משום", "ר\"ש", "בן", "יוחאי"]) else
  false

theorem textualCase (judah : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 10 = ["ולמאן", "דנפקא", "ליה", "מומצאתה", "האי", "אשר", "תאבד", "מאי", "עביד", "ליה"]) ∧
    (priceWord judah ≠ .lost ↔ judah = true) := by
  refine ⟨by decide, ?_⟩
  cases judah <;> decide

theorem consequence (enough : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 6 = ["האי", "אשר", "תאבד", "מאי", "עביד", "ליה"]) ∧
    (((context27ap16.drop 34).take 9 = ["יצתה", "זו", "שאבודה", "הימנו", "ואינה", "מצויה", "אצל", "כל", "אדם"]) ∧ (covered enough true true ≠ covered enough true false ↔ enough = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases enough <;> decide

end Talmud.TheSparePhraseForLostProperty
