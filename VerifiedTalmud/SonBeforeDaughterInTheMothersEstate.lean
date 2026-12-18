import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 111a:7–8. The first flag marks the father’s estate and the second the comparison of the two tribes in the verse. The flags mark a ruling that follows Rabbi Zekharya and its retraction. -/
namespace Talmud.SonBeforeDaughterInTheMothersEstate
open Catalog

def paragraph7 : List String := ["בעלמא", "דריש", "דיו", "ושאני", "הכא", "דאמר", "קרא", "ממטות", "מקיש", "מטה", "האם", "למטה", "האב", "מה", "מטה", "האב", "בן", "קודם", "לבת", "אף", "מטה", "האם", "בן", "קודם", "לבת"]
def paragraph8 : List String := ["רב", "ניתאי", "סבר", "למעבד", "עובדא", "כר'", "זכריה", "בן", "הקצב", "אמר", "ליה", "שמואל", "כמאן", "כזכריה", "אפס", "זכריה", "רבי", "טבלא", "עבד", "עובדא", "כרבי", "זכריה", "בן", "הקצב", "א\"ל", "רב", "נחמן", "מאי", "האי", "א\"ל", "דאמר", "רב", "חיננא", "בר", "שלמיא", "משמיה", "דרב", "הלכה", "כרבי", "זכריה", "בן", "הקצב", "אמר", "ליה", "זיל", "אהדר", "בך", "ואי", "לא", "מפיקנא", "לך", "רב", "חיננא", "בר", "שלמיא", "מאוניך"]

def words : List String := paragraph7 ++ paragraph8
abbrev sonFirst (fathersEstate tribesCompared : Bool) := fathersEstate || tribesCompared
abbrev rulingStands (followsZekharya retracted : Bool) := !followsZekharya || retracted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-zechariah-b-hakatzav» then decide ((words.drop 31).take 4 = ["זכריה", "בן", "הקצב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 3 = ["אמר", "ליה", "שמואל"]) else
  if p = «rabbi-tavla» then decide ((words.drop 41).take 3 = ["רבי", "טבלא", "עבד"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 50).take 3 = ["רב", "נחמן", "מאי"]) else
  if p = «rav-hinnana-b-shelamya» then decide ((words.drop 56).take 5 = ["רב", "חיננא", "בר", "שלמיא", "משמיה"]) else
  if p = «rav» then decide ((words.drop 60).take 3 = ["משמיה", "דרב", "הלכה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-nittai» then decide ((paragraph8.drop 0).take 2 = ["רב", "ניתאי"]) else
  false

theorem textualCase (t : Bool) :
    (participant «rav-nittai» = true) ∧
    ((inPassage «rabbi-zechariah-b-hakatzav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-tavla» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-hinnana-b-shelamya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 12 = ["מה", "מטה", "האב", "בן", "קודם", "לבת", "אף", "מטה", "האם", "בן", "קודם", "לבת"]) ∧
    (sonFirst false t = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (z r : Bool) :
    (participant «rav-nittai» = true) ∧
    ((inPassage «rabbi-zechariah-b-hakatzav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-tavla» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-hinnana-b-shelamya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 69).take 3 = ["זיל", "אהדר", "בך"]) ∧
    (rulingStands z r = false ↔ (z = true ∧ r = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases z <;> cases r <;> decide

end Talmud.SonBeforeDaughterInTheMothersEstate
