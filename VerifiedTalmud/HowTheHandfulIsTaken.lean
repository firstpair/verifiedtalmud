import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11a:4–7. The first flag marks a pebble inside the handful and the second that it lies at the side. Rabbi Yirmeya answers that it is at the side. The first flag marks a full hand and the second wiping it level. Abaye explains to Rava that the baraita naming the fingers teaches levelling with the little finger so that it is neither short nor over. -/
namespace Talmud.HowTheHandfulIsTaken
open Catalog

def paragraph4 : List String := ["מפני", "שאמרו", "הקומץ", "החסר", "או", "היתר", "פסול:", "מאי", "איריא", "משום", "חסר", "ויתר", "ותיפוק", "ליה", "משום", "חציצה", "א\"ר", "ירמיה", "מן", "הצד"]
def paragraph5 : List String := ["אמר", "ליה", "אביי", "לרבא", "כיצד", "קומצין", "אמר", "ליה", "כדקמצי", "אינשי", "איתיביה", "זו", "זרת", "זו", "קמיצה"]
def paragraph6 : List String := ["זו", "אמה", "זו", "אצבע", "זו", "גודל"]
def paragraph7 : List String := ["אלא", "להשוות", "(כלומר", "קומץ", "מלא", "היד", "כדי", "שלא", "יהא", "חסר", "ואחר", "כך", "מוחק", "באצבע", "קטנה", "מלמטה)"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev interposes (pebbleInside fromSide : Bool) := pebbleInside && !fromSide
abbrev validHandful (fullHand levelled : Bool) := fullHand && levelled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 17).take 3 = ["ירמיה", "מן", "הצד"]) else
  if p = «abaye» then decide ((words.drop 20).take 4 = ["אמר", "ליה", "אביי", "לרבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rava» then decide ((paragraph5.drop 3).take 2 = ["לרבא", "כיצד"]) else
  false

theorem textualCase (p : Bool) :
    (participant «rava» = true) ∧
    ((inPassage «rabbi-yirmeyah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 4 = ["ותיפוק", "ליה", "משום", "חציצה"]) ∧
    (interposes true false = true ∧ interposes p true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l : Bool) :
    (participant «rava» = true) ∧
    ((inPassage «rabbi-yirmeyah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 41).take 2 = ["אלא", "להשוות"]) ∧
    (validHandful true l = l ∧ validHandful false l = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.HowTheHandfulIsTaken
