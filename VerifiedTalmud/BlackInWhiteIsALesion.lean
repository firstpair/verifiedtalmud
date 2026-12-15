import VerifiedTalmud.Catalog
/-! 68a:1–2. The flags mark that meat was served and that the guest saw a lesion in it. The meat was found wrapped in his scarf: he had seen a lesion and did not eat, whatever was served. The flags mark that the meat is white and that the spot is white. Rav Ḥisda says a black spot in white meat or a white spot in black meat is a lesion; a spot of the meat’s own color is not. -/
namespace Talmud.BlackInWhiteIsALesion
open Catalog

def paragraph1 : List String := ["איגניב", "לן", "כסא", "דכספא", "בהדי", "דקא", "מעייני", "ואתי", "אשכחוה", "דכרוכה", "בסודריה"]
def paragraph2 : List String := ["אמרי", "ליה", "חזי", "מר", "דלא", "מיכל", "קא", "בעי", "אלא", "לצעורן", "אמר", "להו", "אנא", "מיכל", "אכלי", "וטעמי", "ביה", "טעמא", "דחיורא", "אמרי", "ליה", "חיורא", "לא", "עביד", "לן", "האידנא", "אמר", "להו", "בדקו", "בדוכתיה", "דאמר", "רב", "חסדא", "אוכמא", "בחיורא", "וחיורא", "באוכמתא", "לקותא", "היא", "בדוק", "אשכחוה"]

def words : List String := paragraph1 ++ paragraph2
abbrev lesion (meatWhite spotWhite : Bool) : Bool := meatWhite != spotWhite
abbrev ateIt (served sawLesion : Bool) : Bool := served && !sawLesion

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 41).take 3 = ["דאמר", "רב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 3 = ["אשכחוה", "דכרוכה", "בסודריה"]) ∧
    (ateIt s true = false ∧ ateIt true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 44).take 6 = ["אוכמא", "בחיורא", "וחיורא", "באוכמתא", "לקותא", "היא"]) ∧
    (lesion true false = true ∧ lesion false true = true ∧ lesion c c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BlackInWhiteIsALesion
