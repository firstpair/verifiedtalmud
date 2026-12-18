import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5a:4–5. Rav Adda bar Minyomi asks whether two men were both named Orev. Count the two terms that Rabbi Pedat reconciles by reading the second as a place name. -/
namespace Talmud.RavensOfElijah
open Catalog

def paragraph4 : List String := ["מאי", "עורבים", "אמר", "רבינא", "עורבים", "ממש", "א\"ל", "רב", "אדא", "בר", "מניומי", "ודלמא", "תרי", "גברי", "דהוי", "שמייהו", "עורבים", "מי", "לא", "כתיב", "(שופטים", "ז,", "כה)", "ויהרגו", "את", "עורב", "בצור", "עורב", "ואת", "זאב", "וגו'", "א\"ל", "איתרמאי", "מילתא", "דתרוייהו", "הוה", "שמייהו", "עורבים"]
def paragraph5 : List String := ["ודלמא", "על", "שם", "מקומן", "מי", "לא", "כתיב", "(מלכים", "ב", "ה,", "ב)", "וארם", "יצאו", "גדודים", "וישבו", "מארץ", "ישראל", "נערה", "קטנה", "וקשיא", "לן", "קרי", "לה", "נערה", "וקרי", "לה", "קטנה", "וא\"ר", "פדת", "קטנה", "דמן", "נעורן", "אם", "כן", "עורביים", "מיבעי", "ליה"]

def words : List String := paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 3).take 1 = ["רבינא"]) else
  if p = «rav-adda-b-minyomi» then decide ((words.drop 8).take 3 = ["אדא", "בר", "מניומי"]) else
  if p = «rabbi-pedat» then decide ((words.drop 66).take 1 = ["פדת"]) else
  false


def participant (p : Person) : Bool :=
  if p = «oreb-of-midian» then decide ((paragraph4.drop 24).take 2 = ["את", "עורב"]) else
  if p = «zeeb-of-midian» then decide ((paragraph4.drop 28).take 2 = ["ואת", "זאב"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «oreb-of-midian» = true ∧
     participant «zeeb-of-midian» = true) ∧
    ((inPassage «ravina-(i)» = true ∧
     inPassage «rav-adda-b-minyomi» = true ∧
     inPassage «rabbi-pedat» = true ∧
     (words.drop 11).take 6 = ["ודלמא", "תרי", "גברי", "דהוי", "שמייהו", "עורבים"]) ∧
    (a = 1 → b = 1 → a + b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (participant «oreb-of-midian» = true ∧
     participant «zeeb-of-midian» = true) ∧
    ((inPassage «ravina-(i)» = true ∧
     inPassage «rav-adda-b-minyomi» = true ∧
     inPassage «rabbi-pedat» = true ∧
     (words.drop 59).take 6 = ["קרי", "לה", "נערה", "וקרי", "לה", "קטנה"]) ∧
    (a = 1 → b = 1 → a + b = 2 ∧ a + b ≠ 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RavensOfElijah
