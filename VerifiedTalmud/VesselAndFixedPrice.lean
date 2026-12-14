import VerifiedTalmud.Catalog
/-! 86a:3–4. A true flag means the price was fixed. The second paragraph brings the rule of Rav and Shmuel about a person’s vessels as a challenge. The model keeps only the criterion of the first answer. -/
namespace Talmud.VesselAndFixedPrice
open Catalog

def paragraph3 : List String := ["א\"ל", "הונא", "בריה", "דמר", "זוטרא", "לרבינא", "מכדי", "פירקן", "קתני", "מה", "לי", "פסק", "ומה", "לי", "לא", "פסק", "א\"ל", "פסק", "סמכא", "דעתיה", "לא", "פסק", "לא", "סמכא", "דעתיה"]
def paragraph4 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ת\"ש", "דרב", "ושמואל", "דאמרי", "תרוייהו", "כליו", "של", "אדם", "קונה", "לו", "בכל", "מקום", "לאתויי", "מאי", "לאו", "לאתויי", "רשות", "מוכר", "התם", "דא\"ל", "זיל", "קני"]

def words : List String := paragraph3 ++ paragraph4
abbrev relies (fixed : Bool) := fixed

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 28).take 1 = ["אשי"]) else
  if p = «rav» then decide ((words.drop 30).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 31).take 1 = ["ושמואל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 8 = ["פסק", "סמכא", "דעתיה", "לא", "פסק", "לא", "סמכא", "דעתיה"]) ∧
    (relies f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 7 = ["כליו", "של", "אדם", "קונה", "לו", "בכל", "מקום"]) ∧
    (relies a = relies b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.VesselAndFixedPrice
