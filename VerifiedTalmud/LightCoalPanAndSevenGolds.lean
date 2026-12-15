import VerifiedTalmud.Catalog
/-! 44b:15–17. The flags mark Yom Kippur and that the High Priest carries it. On every other day it was heavy; on this day it was light, so that the weakened High Priest could carry it. Rav Ḥisda lists gold, good gold, gold of Ophir, refined gold, beaten gold, closed gold and gold of Parvayim: seven. -/
namespace Talmud.LightCoalPanAndSevenGolds
open Catalog

def paragraph15 : List String := ["בכל", "יום", "היתה", "כבידה", "והיום", "קלה", "תנא", "בכל", "יום", "היתה", "גלדה", "עבה", "והיום", "רך", "בכל", "יום", "היתה", "קצרה", "והיום", "ארוכה", "מ\"ט", "כדי", "שתהא", "זרועו", "של", "כ\"ג", "מסייעתו"]
def paragraph16 : List String := ["תנא", "בכל", "יום", "לא", "היה", "לה", "ניאשתיק", "והיום", "היה", "לה", "ניאשתיק", "דברי", "בן", "הסגן"]
def paragraph17 : List String := ["בכל", "יום", "היה", "זהבה", "ירוק", "א\"ר", "חסדא", "שבעה", "זהבים", "הן", "זהב", "וזהב", "טוב", "וזהב", "אופיר", "וזהב", "מופז", "וזהב", "שחוט", "וזהב", "סגור", "וזהב", "פרוים", "זהב", "וזהב", "טוב", "דכתיב", "(בראשית", "ב,", "יב)", "וזהב", "הארץ", "ההוא", "טוב", "זהב", "אופיר", "דאתי", "מאופיר", "זהב", "מופז"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev panIsLight (yomKippur highPriestCarries : Bool) : Bool := yomKippur && highPriestCarries
abbrev goldKinds : List String := ["zahav","zahav tov","zahav ofir","zahav mufaz","zahav shachut","zahav sagur","zahav parvayim"]

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 47).take 1 = ["חסדא"]) else
  false

theorem textualCase (y h : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 6 = ["בכל", "יום", "היתה", "כבידה", "והיום", "קלה"]) ∧
    (panIsLight y h = true ↔ y = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases h <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 48).take 3 = ["שבעה", "זהבים", "הן"]) ∧
    (goldKinds.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LightCoalPanAndSevenGolds
