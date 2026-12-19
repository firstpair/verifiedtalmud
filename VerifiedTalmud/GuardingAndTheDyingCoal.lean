import VerifiedTalmud.Catalog
/-! 9b:5–11. Take the mishna’s qualifying property and damage as fixed, including its treatment of partial causation. In the reading where joint use qualifies, compare the joint domain with the injurer’s exclusive domain. For the first resolution associated with Reish Lakish in Ḥizkiyya’s name, the tether may give way and the cover may fall. A coal left alone dies down. A live flame is the contrasting fire case. -/
namespace Talmud.GuardingAndTheDyingCoal
open Catalog

def paragraph5 : List String := ["מתני׳", "כל", "שחבתי", "בשמירתו", "הכשרתי", "את", "נזקו", "הכשרתי", "במקצת", "נזקו", "חבתי", "בתשלומי", "נזקו", "כהכשר", "כל", "נזקו"]
def paragraph6 : List String := ["נכסים", "שאין", "בהן", "מעילה", "נכסים", "שהן", "של", "בני", "ברית", "נכסים", "המיוחדים"]
def paragraph7 : List String := ["ובכל", "מקום", "חוץ", "מרשות", "המיוחדת", "למזיק"]
def paragraph8 : List String := ["ורשות", "הניזק", "והמזיק"]
def paragraph9 : List String := ["כשהזיק", "חב", "המזיק", "לשלם", "תשלומי", "נזק", "במיטב", "הארץ"]
def paragraph10 : List String := ["גמ׳", "ת\"ר", "כל", "שחבתי", "בשמירתו", "הכשרתי", "את", "נזקו", "כיצד", "שור", "ובור", "שמסרן", "לחרש", "שוטה", "וקטן", "והזיקו", "חייב", "לשלם", "מה", "שאין", "כן", "באש"]
def paragraph11 : List String := ["במאי", "עסקינן", "אילימא", "בשור", "קשור", "ובור", "מכוסה", "דכוותה", "גבי", "אש", "גחלת", "מאי", "שנא", "הכא", "ומאי", "שנא", "הכא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context9bp12 : List String := ["אלא", "בשור", "מותר", "ובור", "מגולה", "דכוותה", "גבי", "אש", "שלהבת", "מה", "שאין", "כן", "באש", "דפטור", "והא", "אמר", "ריש", "לקיש", "משמיה", "דחזקיה", "לא", "שנו", "אלא", "שמסר", "לו", "גחלת", "וליבה", "אבל", "שלהבת", "חייב", "מ\"ט", "דהא", "ברי", "הזיקא"]
def context9bp14 : List String := ["שור", "דרכיה", "לנתוקי", "בור", "דרכיה", "לנתורי", "גחלת", "כמה", "דשביק", "לה", "מעמיא", "עמיא", "ואזלא"]
inductive Risk where
  | ox | pit | coal | flame
  deriving DecidableEq
def bestLand (guard eligible ownOnly joint : Bool) :=
  guard && eligible && (!ownOnly || joint)
def expected : Risk → Bool
  | .coal => false
  | _ => true
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context9bp12.drop 16).take 2 = ["ריש", "לקיש"]) else
  if p = «hizkiyah-b-hiyya» then decide ((context9bp12.drop 19).take 1 = ["דחזקיה"]) else
  false

theorem textualCase (g e : Bool) :
    ((words.drop 1).take 3 = ["כל", "שחבתי", "בשמירתו"] ∧
     (words.drop 25).take 2 = ["נכסים", "המיוחדים"] ∧
     (words.drop 29).take 4 = ["חוץ", "מרשות", "המיוחדת", "למזיק"] ∧
     (words.drop 33).take 3 = ["ורשות", "הניזק", "והמזיק"] ∧
     (words.drop 42).take 2 = ["במיטב", "הארץ"]) ∧
    (bestLand g e false true = (g && e) ∧ bestLand g e true false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

theorem consequence (x : Risk) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 53).take 3 = ["שור", "ובור", "שמסרן"] ∧
     (words.drop 68).take 5 = ["אילימא", "בשור", "קשור", "ובור", "מכוסה"]) ∧
    (((context9bp14.drop 0).take 13 = ["שור", "דרכיה", "לנתוקי", "בור", "דרכיה", "לנתורי", "גחלת", "כמה", "דשביק", "לה", "מעמיא", "עמיא", "ואזלא"]) ∧ (expected x = false ↔ x = .coal)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.GuardingAndTheDyingCoal
