import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4a:8–9. Answer 1 takes shegal as a she-dog everywhere; the Psalm then praises a Torah as dear to Israel as the dog is to idolaters. The flag marks the verse about Cyrus. Under answer 2 shegal is a consort, except about Cyrus, where Rabba bar Lima had a tradition that it means a dog. -/
namespace Talmud.ShegalAsConsortOrDog
open Catalog

def paragraph8 : List String := ["אלא", "מעתה", "דכתיב", "(תהלים", "מה,", "י)", "בנות", "מלכים", "ביקרותיך", "נצבה", "שגל", "לימינך", "בכתם", "אופיר", "ואי", "שגל", "כלבתא", "היא", "מאי", "קא", "מבשר", "להו", "נביא", "לישראל", "הכי", "קאמר", "בשכר", "שחביבה", "תורה", "לישראל", "כשגל", "לעובדי", "כוכבים", "זכיתם", "לכתם", "אופיר"]
def paragraph9 : List String := ["ואיבע\"א", "לעולם", "שגל", "מלכתא", "היא", "ורבה", "בר", "לימא", "גמרא", "גמיר", "לה", "ואמאי", "קרי", "לה", "שגל", "שהיתה", "חביבה", "עליו", "כשגל", "אי", "נמי", "שהושיבה", "במקום", "שגל"]

def words : List String := paragraph8 ++ paragraph9
abbrev meansDog (answer : Nat) (aboutCyrus : Bool) := decide (answer = 1) || aboutCyrus

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-lima» then decide ((words.drop 41).take 3 = ["ורבה", "בר", "לימא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-lima» = true ∧
     (words.drop 26).take 7 = ["בשכר", "שחביבה", "תורה", "לישראל", "כשגל", "לעובדי", "כוכבים"]) ∧
    (meansDog 1 false = true ∧ meansDog 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-lima» = true ∧
     (words.drop 37).take 4 = ["לעולם", "שגל", "מלכתא", "היא"]) ∧
    (meansDog 2 false = false ∧ meansDog 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShegalAsConsortOrDog
