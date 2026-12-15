import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35b:7–13. Assume the claimant definitely insists on a different animal. The objection concerns accepting a different tender without proof. Restrict attention to one certain and one uncertain account at this step of the argument. -/
namespace Talmud.CertaintyAndTheSmallerOx
open Catalog

def paragraph7 : List String := ["מתקיף", "לה", "רב", "פפא", "מדרישא", "ברי", "וברי", "סיפא", "נמי", "ברי", "וברי"]
def paragraph8 : List String := ["אימא", "סיפא", "היה", "אחד", "גדול", "ואחד", "קטן", "ניזק", "אומר", "גדול", "הזיק", "ומזיק", "אומר", "לא", "כי", "אלא", "קטן", "הזיק", "אחד", "תם", "ואחד", "מועד", "ניזק", "אומר", "מועד", "הזיק", "והמזיק", "אומר", "לא", "כי", "אלא", "תם", "הזיק", "המוציא", "מחבירו", "עליו", "הראיה"]
def paragraph9 : List String := ["הא", "לא", "מייתי", "ראיה", "שקיל", "כדאמר", "מזיק", "נימא", "תהוי", "תיובתא", "דרבה", "בר", "נתן", "דאמר", "טענו", "חטים", "והודה", "לו", "בשעורים", "פטור"]
def paragraph10 : List String := ["אלא", "בברי", "ושמא"]
def paragraph11 : List String := ["דקאמר", "ברי", "מאן", "דקאמר", "שמא", "מאן", "אי", "נימא", "דקאמר", "ניזק", "ברי", "וקאמר", "מזיק", "שמא", "אכתי", "לימא", "תהוי", "תיובתא", "דרבה", "בר", "נתן"]
def paragraph12 : List String := ["אלא", "דקאמר", "ניזק", "שמא", "וקאמר", "מזיק", "ברי"]
def paragraph13 : List String := ["ומדסיפא", "ניזק", "שמא", "ומזיק", "ברי", "רישא", "נמי", "ניזק", "שמא", "ומזיק", "ברי"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev conflicts (claimCertain : Bool) := claimCertain
abbrev admissible (claimCertain defenseCertain : Bool) := (claimCertain != defenseCertain) && !conflicts claimCertain

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rabba-b-natan» then decide ((words.drop 58).take 3 = ["דרבה", "בר", "נתן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabba-b-natan» = true ∧
     (words.drop 0).take 4 = ["מתקיף", "לה", "רב", "פפא"] ∧
     (words.drop 18).take 4 = ["ניזק", "אומר", "גדול", "הזיק"] ∧
     (words.drop 62).take 6 = ["טענו", "חטים", "והודה", "לו", "בשעורים", "פטור"] ∧
     (words.drop 77).take 8 = ["אי", "נימא", "דקאמר", "ניזק", "ברי", "וקאמר", "מזיק", "שמא"]) ∧
    (conflicts true = true ∧ admissible true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabba-b-natan» = true ∧
     (words.drop 92).take 7 = ["אלא", "דקאמר", "ניזק", "שמא", "וקאמר", "מזיק", "ברי"] ∧
     (words.drop 104).take 6 = ["רישא", "נמי", "ניזק", "שמא", "ומזיק", "ברי"]) ∧
    (admissible c d = true ↔ c = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.CertaintyAndTheSmallerOx
