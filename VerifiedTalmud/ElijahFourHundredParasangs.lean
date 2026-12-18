import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 40a:3–4. Count four mil to a parasang. The rate is an assumption of the model. Count the three deeds and Torah study, which is set against them all. -/
namespace Talmud.ElijahFourHundredParasangs
open Catalog

def paragraph3 : List String := ["רב", "כהנא", "הוה", "קמזבין", "דיקולי", "תבעתיה", "ההיא", "מטרוניתא", "אמר", "לה", "איזיל", "איקשיט", "נפשאי", "סליק", "וקנפיל", "מאיגרא", "לארעא", "אתא", "אליהו", "קבליה", "אמר", "ליה", "אטרחתן", "ארבע", "מאה", "פרסי", "א\"ל", "מי", "גרם", "לי", "לאו", "עניותא", "יהב", "ליה", "שיפא", "דדינרי"]
def paragraph4 : List String := ["רמי", "ליה", "רבא", "לרב", "נחמן", "תנן", "אלו", "דברים", "שאדם", "עושה", "אותן", "ואוכל", "פירותיהן", "בעולם", "הזה", "והקרן", "קיימת", "לו", "לעולם", "הבא", "אלו", "הן", "כיבוד", "אב", "ואם", "וגמילות", "חסדים", "והבאת", "שלום", "שבין", "אדם", "לחבירו", "ותלמוד", "תורה", "כנגד", "כולם"]

def words : List String := paragraph3 ++ paragraph4


def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 18).take 1 = ["אליהו"]) else
  if p = «rava» then decide ((words.drop 38).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 40).take 1 = ["נחמן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph3.drop 0).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (p : Nat) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «elijah» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 4 = ["אטרחתן", "ארבע", "מאה", "פרסי"]) ∧
    (p = 400 → p * 4 = 1600)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a t : Nat) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «elijah» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 58).take 14 = ["כיבוד", "אב", "ואם", "וגמילות", "חסדים", "והבאת", "שלום", "שבין", "אדם", "לחבירו", "ותלמוד", "תורה", "כנגד", "כולם"]) ∧
    (a = 3 → t = 1 → a + t = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ElijahFourHundredParasangs
