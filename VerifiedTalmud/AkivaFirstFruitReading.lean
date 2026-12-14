import VerifiedTalmud.Catalog
/-! 17a:7–9. Assuming placement is required in both accounts, compare Rabbi Akiva’s recitation requirement with the sages’ position reported by Rabbi Yohanan. The sages’ ruling makes changing placement decisive for either value of the recitation flag. -/
namespace Talmud.AkivaFirstFruitReading
open Catalog

def paragraph7 : List String := ["מתני'", "האוכל", "בכורים", "עד", "שלא", "קרא", "עליהם", "קדשי", "קדשים", "חוץ", "לקלעים", "קדשים", "קלים", "ומעשר", "שני", "חוץ", "לחומה", "השובר", "את", "העצם", "בפסח", "הטהור", "ה\"ז", "לוקה", "ארבעים", "אבל", "המותיר", "בטהור", "והשובר", "בטמא", "אינו", "לוקה", "ארבעים"]
def paragraph8 : List String := ["הנוטל", "אם", "על", "הבנים", "רבי", "יהודה", "אומר", "לוקה", "ואינו", "משלח", "וחכמים", "אומרים", "משלח", "ואינו", "לוקה", "זה", "הכלל", "כל", "מצות", "לא", "תעשה", "שיש", "בה", "קום", "עשה", "אין", "חייבין", "עליה:"]
def paragraph9 : List String := ["גמ׳", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "זו", "דברי", "רבי", "עקיבא", "סתימתאה", "אבל", "חכמים", "אומרים", "בכורים", "הנחה", "מעכבת", "בהן", "קריאה", "אין", "מעכבת", "בהן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev strict (placed readAloud : Bool) := placed && readAloud
abbrev sages (placed _ : Bool) := placed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 68).take 1 = ["יוחנן"]) else
  if p = «rabbi-akiva» then decide ((words.drop 72).take 1 = ["עקיבא"]) else
  false

theorem textualCase (p r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 6 = ["האוכל", "בכורים", "עד", "שלא", "קרא", "עליהם"] ∧
     (words.drop 69).take 5 = ["זו", "דברי", "רבי", "עקיבא", "סתימתאה"] ∧
     (words.drop 77).take 8 = ["בכורים", "הנחה", "מעכבת", "בהן", "קריאה", "אין", "מעכבת", "בהן"]) ∧
    (strict p r ≠ sages p r ↔ p = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

theorem consequence (a b r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 62).take 7 = ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן"] ∧
     (words.drop 74).take 7 = ["אבל", "חכמים", "אומרים", "בכורים", "הנחה", "מעכבת", "בהן"]) ∧
    (sages a r ≠ sages b r ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases r <;> decide

end Talmud.AkivaFirstFruitReading
