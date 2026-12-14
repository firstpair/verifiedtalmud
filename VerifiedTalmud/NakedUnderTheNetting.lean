import VerifiedTalmud.Catalog
/-! 10b:12–14. The first flag marks that he puts his head outside the netting, the second netting ten handbreadths high. Rav Taḥalifa bar Avimi (not modeled: the catalog spells a similar name bar Avdimi) reports Shmuel: he puts his head out and recites. With the flags as above: netting ten handbreadths high is a tent of its own, like a house; one standing naked in a house may not put his head out the window and recite. -/
namespace Talmud.NakedUnderTheNetting
open Catalog

def paragraph12 : List String := ["אמר", "רב", "תחליפא", "בר", "אבימי", "אמר", "שמואל", "הישן", "בכילה", "ערום", "מוציא", "ראשו", "חוץ", "לכילה", "וקורא", "קריאת", "שמע"]
def paragraph13 : List String := ["מיתיבי", "הישן", "בכילה", "ערום", "לא", "יוציא", "ראשו", "חוץ", "לכילה", "ויקרא", "קריאת", "שמע", "הכא", "במאי", "עסקינן", "כשגבוהה", "עשרה"]
def paragraph14 : List String := ["ה\"נ", "מסתברא", "מדקתני", "סיפא", "הא", "למה", "זה", "דומה", "לעומד", "בבית", "ערום", "שלא", "יוציא", "ראשו", "חוץ", "לחלון", "ויקרא", "קריאת", "שמע", "שמע", "מינה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev mayRecite (headOut tenHigh : Bool) := headOut && !tenHigh

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 3 = ["אמר", "שמואל", "הישן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 7 = ["מוציא", "ראשו", "חוץ", "לכילה", "וקורא", "קריאת", "שמע"]) ∧
    (mayRecite true false = true ∧ mayRecite false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 2 = ["כשגבוהה", "עשרה"]) ∧
    (mayRecite true true = false ∧ mayRecite h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NakedUnderTheNetting
