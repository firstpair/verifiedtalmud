import VerifiedTalmud.Catalog
/-! 96a:1–3. The second flag marks a husband, whose claim rests on avoiding enmity. Heirs have no such claim, whether or not they maintain her. Count pouring the cup, making the bed and washing as one service each. -/
namespace Talmud.WidowFindAndThreeServices
open Catalog

def paragraph1 : List String := ["תא", "שמע", "אמר", "רבי", "זירא", "אמר", "שמואל", "מציאת", "אלמנה", "לעצמה", "אי", "אמרת", "בשלמא", "הניזונת", "תנן", "שפיר", "אלא", "אי", "אמרת", "ניזונת", "תנן", "ניהוו", "כבעל", "מה", "בעל", "מציאת", "אשה", "לבעלה", "הכא", "נמי", "מציאת", "אשה", "ליורשים"]
def paragraph2 : List String := ["לעולם", "אימא", "לך", "ניזונת", "תנן", "טעמא", "מאי", "אמור", "רבנן", "מציאת", "אשה", "לבעלה", "דלא", "תיהוי", "לה", "איבה", "הני", "תיהוי", "להו", "איבה"]
def paragraph3 : List String := ["אמר", "רבי", "יוסי", "בר", "חנינא", "כל", "מלאכות", "שהאשה", "עושה", "לבעלה", "אלמנה", "עושה", "ליורשים", "חוץ", "ממזיגת", "הכוס", "והצעת", "המטה", "והרחצת", "פניו", "ידיו", "ורגליו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev findToProvider (maintained providerIsHusband : Bool) := maintained && providerIsHusband

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["רבי", "זירא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 54).take 4 = ["רבי", "יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 7).take 3 = ["מציאת", "אלמנה", "לעצמה"]) ∧
    (findToProvider m false = false ∧ (findToProvider m true = true ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c b w : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 66).take 9 = ["חוץ", "ממזיגת", "הכוס", "והצעת", "המטה", "והרחצת", "פניו", "ידיו", "ורגליו"]) ∧
    (c = 1 → b = 1 → w = 1 → c + b + w = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WidowFindAndThreeServices
