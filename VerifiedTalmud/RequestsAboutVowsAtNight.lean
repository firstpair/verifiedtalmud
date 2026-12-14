import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77a:8–10. Because annulment at night is already in the Mishnah, Rav’s ruling is restated as concerning requests to dissolve vows. A false first flag marks such a request. Rabbi Abba asks Rav Huna whether he said that Rav was silent or that he was drinking. Rav Ika bar Avin’s report in paragraph 10 breaks off and is quoted but not modeled. -/
namespace Talmud.RequestsAboutVowsAtNight
open Catalog

def paragraph8 : List String := ["אמר", "ר'", "אבא", "אמר", "רב", "הונא", "אמר", "רב", "הלכה", "מפירין", "נדרים", "בלילה", "והא", "מתניתין", "היא", "נדרה", "בלילי", "שבת", "אלא", "אימא", "הלכה", "נשאלין", "בלילה"]
def paragraph9 : List String := ["א\"ל", "ר'", "אבא", "לרב", "הונא", "אמר", "רב", "הכי", "א\"ל", "אישתיק", "אמר", "ליה", "אישתיק", "קא", "אמרת", "או", "שתי", "קאמרת"]
def paragraph10 : List String := ["אמר", "רב", "איקא", "בר", "אבין", "איזדקיק", "ליה", "רב", "לרבה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev alreadyInMishnah (annulment atNight : Bool) := annulment && atNight
abbrev showsAssent (silent drinking : Bool) := silent && !drinking

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 4 = ["אבא", "אמר", "רב", "הונא"]) else
  if p = «rav-huna» then decide ((words.drop 4).take 4 = ["רב", "הונא", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 6).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rav-ika-b-avin» then decide ((words.drop 42).take 4 = ["רב", "איקא", "בר", "אבין"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-ika-b-avin» = true ∧
     (words.drop 8).take 7 = ["הלכה", "מפירין", "נדרים", "בלילה", "והא", "מתניתין", "היא"] ∧
     (words.drop 18).take 5 = ["אלא", "אימא", "הלכה", "נשאלין", "בלילה"]) ∧
    (alreadyInMishnah a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-ika-b-avin» = true ∧
     (words.drop 35).take 6 = ["אישתיק", "קא", "אמרת", "או", "שתי", "קאמרת"] ∧
     (words.drop 46).take 4 = ["איזדקיק", "ליה", "רב", "לרבה"]) ∧
    (showsAssent true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RequestsAboutVowsAtNight
