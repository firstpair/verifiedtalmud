import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 37b:10–11. He did not know where the soul leaves the body until he reached the neck. Ḥizkiya his brother objects from the earth that swallowed Korah’s company; the answer distinguishes harm from good. -/
namespace Talmud.CainAndTheMouthOfTheEarth
open Catalog

def paragraph10 : List String := ["הוו", "יודעים", "כו':", "אמר", "רב", "יהודה", "בריה", "דר'", "חייא", "מלמד", "שעשה", "קין", "בהבל", "אחיו", "חבורות", "חבורות", "פציעות", "פציעות", "שלא", "היה", "יודע", "מהיכן", "נשמה", "יוצאה", "עד", "שהגיע", "לצוארו"]
def paragraph11 : List String := ["וא\"ר", "יהודה", "בריה", "דר'", "חייא", "מיום", "שפתחה", "הארץ", "את", "פיה", "וקיבלתו", "לדמו", "של", "הבל", "שוב", "לא", "פתחה", "שנאמר", "(ישעיהו", "כד,", "טז)", "מכנף", "הארץ", "זמירות", "שמענו", "צבי", "לצדיק", "מכנף", "הארץ", "ולא", "מפי", "הארץ", "איתיביה", "חזקיה", "אחיו", "(במדבר", "טז,", "לב)", "ותפתח", "הארץ", "את", "פיה", "א\"ל", "לרעה", "פתחה", "לטובה", "לא", "פתחה"]

def words : List String := paragraph10 ++ paragraph11
abbrev victimOf (p : Person) : Option Person := if p = «cain» then some «abel» else none
abbrev openedAgain (forHarm forGood : Bool) := forHarm && !forGood

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((words.drop 4).take 3 = ["רב", "יהודה", "בריה"]) else
  if p = «cain» then decide ((words.drop 11).take 1 = ["קין"]) else
  if p = «abel» then decide ((words.drop 12).take 2 = ["בהבל", "אחיו"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 60).take 2 = ["חזקיה", "אחיו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((paragraph10.drop 8).take 2 = ["חייא", "מלמד"]) else
  if p = «isaiah» then decide ((paragraph11.drop 18).take 3 = ["(ישעיהו", "כד,", "טז)"]) else
  false

theorem textualCase  :
    (participant «rabbi-chiyya» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «yehudah-b-hiyya» = true ∧
     inPassage «cain» = true ∧
     inPassage «abel» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 10).take 8 = ["שעשה", "קין", "בהבל", "אחיו", "חבורות", "חבורות", "פציעות", "פציעות"]) ∧
    (victimOf «cain» = some «abel»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h g : Bool) :
    (participant «rabbi-chiyya» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «yehudah-b-hiyya» = true ∧
     inPassage «cain» = true ∧
     inPassage «abel» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 70).take 5 = ["לרעה", "פתחה", "לטובה", "לא", "פתחה"]) ∧
    (openedAgain h g = true ↔ h = true ∧ g = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> cases g <;> decide

end Talmud.CainAndTheMouthOfTheEarth
