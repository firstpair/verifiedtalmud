import VerifiedTalmud.Catalog
/-! 47b:2–4. The flag says shreds of foreskin that invalidate the circumcision remain; then they circumcise him a second time, and immerse him once he has healed. The flag says something interposes between the body and the water; whatever interposes for a menstruating woman interposes for a convert and an emancipated slave. -/
namespace Talmud.ConvertCircumcisedAgainThenImmersed
open Catalog

def paragraph2 : List String := ["קיבל", "מלין", "אותו", "מיד", "נשתיירו", "בו", "ציצין", "המעכבין", "את", "המילה", "חוזרים", "ומלין", "אותו", "שניה", "נתרפא", "מטבילין", "אותו", "מיד", "ושני", "ת\"ח", "עומדים", "על", "גביו", "ומודיעין", "אותו", "מקצת", "מצות", "קלות", "ומקצת", "מצות", "חמורות", "טבל", "ועלה", "הרי", "הוא", "כישראל", "לכל", "דבריו"]
def paragraph3 : List String := ["אשה", "נשים", "מושיבות", "אותה", "במים", "עד", "צוארה", "ושני", "ת\"ח", "עומדים", "לה", "מבחוץ", "ומודיעין", "אותה", "מקצת", "מצות", "קלות", "ומקצת", "מצות", "חמורות"]
def paragraph4 : List String := ["אחד", "גר", "ואחד", "עבד", "משוחרר", "ובמקום", "שנדה", "טובלת", "שם", "גר", "ועבד", "משוחרר", "טובלין", "וכל", "דבר", "שחוצץ", "בטבילה", "חוצץ", "בגר", "ובעבד", "משוחרר", "ובנדה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev circumciseAgain (shredsRemain : Bool) : Bool := shredsRemain
abbrev immersionValid (interposes : Bool) : Bool := !interposes

theorem textualCase (a : Bool) :
    ((words.drop 4).take 10 = ["נשתיירו", "בו", "ציצין", "המעכבין", "את", "המילה", "חוזרים", "ומלין", "אותו", "שניה"]) ∧
    (circumciseAgain a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 71).take 9 = ["וכל", "דבר", "שחוצץ", "בטבילה", "חוצץ", "בגר", "ובעבד", "משוחרר", "ובנדה"]) ∧
    (immersionValid a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ConvertCircumcisedAgainThenImmersed
