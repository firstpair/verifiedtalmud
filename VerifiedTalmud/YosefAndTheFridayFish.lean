import VerifiedTalmud.Catalog
/-! 119a:5. The fishermen approach Yosef because of his established practice before Shabbat. Follow just the reported route. After the fish swallowed the pearl and was caught, Yosef still had to buy and open it. The aligned gloss counts vessels of gold dinars from the sale. Assume the reported sale after discovery and count only proceeds from this pearl. The elder’s closing maxim supplies no universal rate of return. -/
namespace Talmud.YosefAndTheFridayFish
open Catalog

def words : List String := ["יוסף", "מוקיר", "שבי", "הוה", "ההוא", "נכרי", "בשבבותיה", "דהוה", "נפישי", "נכסיה", "טובא", "אמרי", "ליה", "כלדאי", "כולהו", "נכסי", "יוסף", "מוקר", "שבי", "אכיל", "להו", "אזל", "זבנינהו", "לכולהו", "ניכסי", "זבן", "בהו", "מרגניתא", "אותבה", "בסייניה", "בהדי", "דקא", "עבר", "מברא", "אפרחיה", "זיקא", "שדייה", "במיא", "בלעיה", "כוורא", "אסקוה", "אייתוה", "אפניא", "דמעלי", "שבתא", "אמרי", "מאן", "זבין", "כי", "השתא", "אמרי", "להו", "זילו", "אמטיוהו", "לגבי", "יוסף", "מוקר", "שבי", "דרגיל", "דזבין", "אמטיוה", "ניהליה", "זבניה", "קרעיה", "אשכח", "ביה", "מרגניתא", "זבניה", "בתליסר", "עיליתא", "דדינרי", "דדהבא", "פגע", "ביה", "ההוא", "סבא", "אמר", "מאן", "דיזיף", "שבתא", "פרעיה", "שבתא"]

abbrev found874 (swallowed caught bought opened : Bool) := swallowed && caught && bought && opened
abbrev proceeds874 (found : Bool) : Nat := if found then 13 else 0

def inPassage (p : Person) : Bool :=
  if p = «yosef-mokir-shabbat» then decide ((words.drop 0).take 3 = ["יוסף", "מוקיר", "שבי"]) else
  false

theorem textualCase (bought opened : Bool) :
    (inPassage «yosef-mokir-shabbat» = true ∧
     (words.drop 38).take 2 = ["בלעיה", "כוורא"] ∧
     (words.drop 54).take 6 = ["לגבי", "יוסף", "מוקר", "שבי", "דרגיל", "דזבין"]) ∧
    (found874 true true bought opened = true ↔ bought = true ∧ opened = true) := by
  refine ⟨by decide, ?_⟩
  cases bought <;> cases opened <;> decide

theorem consequence (swallowed caught : Bool) :
    (inPassage «yosef-mokir-shabbat» = true ∧
     (words.drop 62).take 10 = ["זבניה", "קרעיה", "אשכח", "ביה", "מרגניתא", "זבניה", "בתליסר", "עיליתא", "דדינרי", "דדהבא"]) ∧
    (proceeds874 (found874 swallowed caught true true) = 13 ↔ swallowed = true ∧ caught = true) := by
  refine ⟨by decide, ?_⟩
  cases swallowed <;> cases caught <;> decide

end Talmud.YosefAndTheFridayFish
