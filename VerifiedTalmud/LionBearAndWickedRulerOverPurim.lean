import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11a:4–6. They eat and drink like a bear, are coated with flesh like a bear, grow their hair like a bear, and have no rest like a bear: four. Reish Lakish reads the roaring lion as Nebuchadnezzar, the bear as Ahasuerus and the wicked ruler as Haman. The flags mark that Israel was lazy and that they did not engage in Torah. Through both, “the enemy of the Holy One” became poor. Rabbi Elazar is the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.LionBearAndWickedRulerOverPurim
open Catalog

def paragraph4 : List String := ["ריש", "לקיש", "פתח", "לה", "פתחא", "להא", "פרשתא", "מהכא", "(משלי", "כח,", "טו)", "ארי", "נוהם", "ודוב", "שוקק", "מושל", "רשע", "על", "עם", "דל", "ארי", "נוהם", "זה", "נבוכדנצר", "הרשע", "דכתיב", "ביה", "(ירמיהו", "ד,", "ז)", "עלה", "אריה", "מסובכו", "דוב", "שוקק", "זה", "אחשורוש", "דכתיב", "ביה", "(דניאל", "ז,", "ה)", "וארו", "חיוה", "אחרי", "תניינה", "דמיה", "לדוב", "ותני", "רב", "יוסף", "אלו", "פרסיים", "שאוכלין", "ושותין", "כדוב", "ומסורבלין", "בשר", "כדוב", "ומגדלין", "שער", "כדוב", "ואין", "להם", "מנוחה", "כדוב"]
def paragraph5 : List String := ["מושל", "רשע", "זה", "המן", "על", "עם", "דל", "אלו", "ישראל", "שהם", "דלים", "מן", "המצות"]
def paragraph6 : List String := ["ר'", "אלעזר", "פתח", "לה", "פתחא", "להא", "פרשתא", "מהכא", "(קהלת", "י,", "יח)", "בעצלתים", "ימך", "המקרה", "ובשפלות", "ידים", "ידלוף", "הבית", "בשביל", "עצלות", "שהיה", "להם", "לישראל", "שלא", "עסקו", "בתורה", "נעשה", "שונאו", "של", "הקב\"ה", "מך", "ואין", "מך", "אלא", "עני", "שנאמר", "(ויקרא", "כז,", "ח)", "ואם", "מך", "הוא", "מערכך", "ואין", "מקרה", "אלא", "הקב\"ה", "שנאמר", "(תהלים", "קד,", "ג)", "המקרה", "במים", "עליותיו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev bearTraits (eating flesh hair restless : Nat) : Nat := eating + flesh + hair + restless
abbrev godMadePoor (lazy neglectedTorah : Bool) : Bool := lazy && neglectedTorah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["ריש", "לקיש"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 23).take 1 = ["נבוכדנצר"]) else
  if p = «ahasuerus» then decide ((words.drop 36).take 1 = ["אחשורוש"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 49).take 2 = ["רב", "יוסף"]) else
  if p = «haman» then decide ((words.drop 69).take 1 = ["המן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 80).take 1 = ["אלעזר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((paragraph4.drop 27).take 1 = ["(ירמיהו"]) else
  if p = «daniel» then decide ((paragraph4.drop 39).take 1 = ["(דניאל"]) else
  false

theorem textualCase (e f h r : Nat) :
    (participant «jeremiah» = true ∧
     participant «daniel» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «haman» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 62).take 4 = ["ואין", "להם", "מנוחה", "כדוב"]) ∧
    (e = 1 → f = 1 → h = 1 → r = 1 → bearTraits e f h r = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold bearTraits
  omega

theorem consequence (l n : Bool) :
    (participant «jeremiah» = true ∧
     participant «daniel» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «haman» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 102).take 3 = ["שלא", "עסקו", "בתורה"]) ∧
    (godMadePoor l n = true ↔ l = true ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> cases n <;> decide

end Talmud.LionBearAndWickedRulerOverPurim
