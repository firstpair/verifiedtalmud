import VerifiedTalmud.Catalog
/-! 45a:1. Read the associations in Rav Ḥisda’s list as wordplay on luster, spinning into thread, closing the shops and the color of bulls’ blood. None of these four cues identifies two names. Add Ophir to these four. Counting gold and good gold separately yields Rav Ḥisda’s seven names. Rav Ashi treats those terms as grades within each of five varieties. -/
namespace Talmud.FourNamesForGold
open Catalog

def words : List String := ["שדומה", "לפז", "זהב", "שחוט", "שנטוה", "כחוט", "זהב", "סגור", "בשעה", "שנפתח", "כל", "החנויות", "נסגרות", "זהב", "פרוים", "שדומה", "לדם", "הפרים"]

def context44bp17 : List String := ["בכל", "יום", "היה", "זהבה", "ירוק", "א\"ר", "חסדא", "שבעה", "זהבים", "הן", "זהב", "וזהב", "טוב", "וזהב", "אופיר", "וזהב", "מופז", "וזהב", "שחוט", "וזהב", "סגור", "וזהב", "פרוים", "זהב", "וזהב", "טוב", "דכתיב", "(בראשית", "ב,", "יב)", "וזהב", "הארץ", "ההוא", "טוב", "זהב", "אופיר", "דאתי", "מאופיר", "זהב", "מופז"]
def context45ap2 : List String := ["רב", "אשי", "אמר", "חמשה", "הן", "וכל", "חד", "וחד", "אית", "ביה", "זהב", "וזהב", "טוב", "תניא", "נמי", "הכי", "בכל", "יום", "היה", "זהבה", "ירוק", "והיום", "אדום", "והיינו", "זהב", "פרוים", "שדומה", "לדם", "הפרים"]
inductive Gold where
  | mufaz | shahut | sagur | parvayim
  deriving DecidableEq
inductive Image where
  | luster | thread | shops | bullsBlood
  deriving DecidableEq
def imageOf : Gold → Image
  | .mufaz => .luster
  | .shahut => .thread
  | .sagur => .shops
  | .parvayim => .bullsBlood
def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context44bp17.drop 5).take 2 = ["א\"ר", "חסדא"]) else
  if p = «rav-ashi» then decide ((context45ap2.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a b : Gold) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 2 = ["שדומה", "לפז"] ∧
     (words.drop 4).take 2 = ["שנטוה", "כחוט"] ∧
     (words.drop 10).take 3 = ["כל", "החנויות", "נסגרות"] ∧
     (words.drop 15).take 3 = ["שדומה", "לדם", "הפרים"]) ∧
    (((context44bp17.drop 15).take 8 = ["וזהב", "מופז", "וזהב", "שחוט", "וזהב", "סגור", "וזהב", "פרוים"]) ∧ (imageOf a = imageOf b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 13).take 5 = ["זהב", "פרוים", "שדומה", "לדם", "הפרים"]) ∧
    (((context44bp17.drop 15).take 8 = ["וזהב", "מופז", "וזהב", "שחוט", "וזהב", "סגור", "וזהב", "פרוים"] ∧ (context45ap2.drop 3).take 10 = ["חמשה", "הן", "וכל", "חד", "וחד", "אית", "ביה", "זהב", "וזהב", "טוב"]) ∧ (([Gold.mufaz,.shahut,.sagur,.parvayim].length + 1) = 5 ∧ 5 + 2 = 7 ∧ imageOf .parvayim = .bullsBlood)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourNamesForGold
