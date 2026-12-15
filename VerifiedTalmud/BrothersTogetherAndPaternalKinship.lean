import VerifiedTalmud.Catalog
/-! 17b:4–9. Assume a valid semantic match and test whether a closer verbal match is available. Within the sibling cases suggested by Jacob’s sons, require shared paternal inheritance. This excludes the broader kinship usage in the Lot example. -/
namespace Talmud.BrothersTogetherAndPaternalKinship
open Catalog

def paragraph4 : List String := ["ולילף", "אחוה", "אחוה", "מעריות", "דנין", "אחים", "מאחים", "ואין", "דנין", "אחים", "מאחיך"]
def paragraph5 : List String := ["מאי", "נפקא", "מינה", "הא", "תנא", "דבי", "רבי", "ישמעאל", "(ויקרא", "יד,", "לט)", "ושב", "הכהן", "(ויקרא", "יד,", "מד)", "ובא", "הכהן", "זו", "היא", "שיבה", "זו", "היא", "ביאה", "ה\"מ", "היכא", "דליכא", "מידי", "דדמי", "ליה", "אבל", "היכא", "דאיכא", "מידי", "דדמי", "ליה", "מדדמי", "ליה", "ילפינן"]
def paragraph6 : List String := ["ולילף", "אחוה", "אחוה", "מלוט", "דכתיב", "(בראשית", "יג,", "ח)", "כי", "אנשים", "אחים", "אנחנו", "מסתברא", "מבני", "יעקב", "הוה", "ליה", "למילף", "משום", "דמפני", "מדהוה", "ליה", "למכתב", "שנים", "עשר", "עבדיך", "בני", "אבינו", "וכתיב", "אחים", "ש\"מ", "לאפנויי"]
def paragraph7 : List String := ["ואיצטריך", "למכתב", "אחים", "ואיצטריך", "למכתב", "יחדו", "דאי", "כתב", "רחמנא", "אחים", "ה\"א", "לילף", "אחוה", "אחוה", "מלוט", "וכי", "תימא", "לא", "מפני", "לאיי", "אפנויי", "מפני", "מדהוה", "ליה", "למכתב", "רעים", "וכתיב", "אחים", "שמע", "מינה", "לאפנויי", "כתב", "רחמנא", "יחדו", "המיוחדים", "בנחלה"]
def paragraph8 : List String := ["ואי", "כתב", "רחמנא", "יחדו", "הוה", "אמינא", "דמייחדי", "באבא", "ובאמא", "צריכא"]
def paragraph9 : List String := ["והא", "מהיכא", "תיתי", "יבום", "בנחלה", "תלא", "רחמנא", "ונחלה", "מן", "האב", "ולא", "מן", "האם", "היא", "איצטריך", "סד\"א", "הואיל", "וחידוש", "הוא", "דקמשתרי", "ערוה", "גביה", "אימא", "עד", "דמייחדי", "באבא", "ובאמא", "צריכא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev useSynonym (exactAvailable sameMeaning : Bool) := !exactAvailable && sameMeaning
abbrev brothers (paternal maternal : Bool) := (paternal || maternal) && paternal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 17).take 2 = ["רבי", "ישמעאל"]) else
  if p = «lot» then decide ((words.drop 53).take 1 = ["מלוט"]) else
  if p = «jacob» then decide ((words.drop 64).take 1 = ["יעקב"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «lot» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 4).take 7 = ["דנין", "אחים", "מאחים", "ואין", "דנין", "אחים", "מאחיך"] ∧
     (words.drop 15).take 4 = ["תנא", "דבי", "רבי", "ישמעאל"] ∧
     (words.drop 29).take 6 = ["זו", "היא", "שיבה", "זו", "היא", "ביאה"] ∧
     (words.drop 41).take 9 = ["אבל", "היכא", "דאיכא", "מידי", "דדמי", "ליה", "מדדמי", "ליה", "ילפינן"]) ∧
    (useSynonym e true = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p m : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «lot» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 50).take 4 = ["ולילף", "אחוה", "אחוה", "מלוט"] ∧
     (words.drop 62).take 6 = ["מסתברא", "מבני", "יעקב", "הוה", "ליה", "למילף"] ∧
     (words.drop 113).take 5 = ["כתב", "רחמנא", "יחדו", "המיוחדים", "בנחלה"] ∧
     (words.drop 135).take 7 = ["ונחלה", "מן", "האב", "ולא", "מן", "האם", "היא"]) ∧
    (brothers p m = p ∧ brothers true false = true ∧ brothers false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

end Talmud.BrothersTogetherAndPaternalKinship
