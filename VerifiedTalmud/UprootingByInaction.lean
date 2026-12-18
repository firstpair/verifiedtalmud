import VerifiedTalmud.Catalog
/-! 90b:1–6. The flags say whether the ruling only requires refraining and whether a prophet commands a temporary measure. It was an active violation commanded by a prophet for the moment. -/
namespace Talmud.UprootingByInaction
open Catalog

def paragraph1 : List String := ["אמר", "ליה", "בעאי", "לאותובך", "ערל", "הזאה"]
def paragraph2 : List String := ["ואזמל", "סדין", "בציצית"]
def paragraph3 : List String := ["וכבשי", "עצרת", "ושופר"]
def paragraph4 : List String := ["ולולב", "השתא", "דשנית", "לן", "שב", "ואל", "תעשה", "לא", "מיעקר", "הוא", "כולהו", "נמי", "שב", "ואל", "תעשה", "נינהו"]
def paragraph5 : List String := ["ת\"ש", "(דברים", "יח,", "טו)", "אליו", "תשמעון", "אפילו", "אומר", "לך", "עבור", "על", "אחת", "מכל", "מצות", "שבתורה", "כגון", "אליהו", "בהר", "הכרמל", "הכל", "לפי", "שעה", "שמע", "לו"]
def paragraph6 : List String := ["שאני", "התם", "דכתיב", "אליו", "תשמעון", "וליגמר", "מיניה", "מיגדר", "מילתא", "שאני:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayUproot2218 (passive prophet : Bool) := passive || prophet

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 44).take 1 = ["אליהו"]) else
  false

theorem textualCase (p q : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 13).take 9 = ["השתא", "דשנית", "לן", "שב", "ואל", "תעשה", "לא", "מיעקר", "הוא"]) ∧
    (mayUproot2218 p q = true ↔ p = true ∨ q = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

theorem consequence  :
    (inPassage «elijah» = true ∧
     (words.drop 43).take 9 = ["כגון", "אליהו", "בהר", "הכרמל", "הכל", "לפי", "שעה", "שמע", "לו"]) ∧
    (mayUproot2218 false true = true ∧ mayUproot2218 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UprootingByInaction
