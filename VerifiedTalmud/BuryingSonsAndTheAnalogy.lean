import VerifiedTalmud.Catalog
/-! 5b:2–3. Torah and acts of kindness are explicit in the verse of kindness and truth. Burying sons is not, and without a further derivation it has no source. A verbal analogy between the word for iniquity in the two verses. -/
namespace Talmud.BuryingSonsAndTheAnalogy
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "רבי", "יוחנן", "בשלמא", "תורה", "וגמילות", "חסדים", "דכתיב", "(משלי", "טז,", "ו)", "בחסד", "ואמת", "יכופר", "עון", "חסד", "זו", "גמילות", "חסדים", "שנאמר", "(משלי", "כא,", "כא)", "רודף", "צדקה", "וחסד", "ימצא", "חיים", "צדקה", "וכבוד", "אמת", "זו", "תורה", "שנאמר", "(משלי", "כג,", "כג)", "אמת", "קנה", "ואל", "תמכור", "אלא", "קובר", "את", "בניו", "מנין"]
def paragraph3 : List String := ["תנא", "ליה", "ההוא", "סבא", "משום", "ר'", "שמעון", "בן", "יוחאי", "אתיא", "עון", "עון", "כתיב", "הכא", "בחסד", "ואמת", "יכופר", "עון", "וכתיב", "התם", "(ירמיהו", "לב,", "יח)", "ומשלם", "עון", "אבות", "אל", "חיק", "בניהם."]

def words : List String := paragraph2 ++ paragraph3
abbrev sourced (verseExplicit analogy : Bool) := verseExplicit || analogy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 5 = ["אמר", "ליה", "רבי", "יוחנן", "בשלמא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 53).take 4 = ["שמעון", "בן", "יוחאי", "אתיא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 5 = ["אלא", "קובר", "את", "בניו", "מנין"]) ∧
    (sourced true a = true ∧ sourced false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 56).take 3 = ["אתיא", "עון", "עון"]) ∧
    (sourced false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuryingSonsAndTheAnalogy
