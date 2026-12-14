import VerifiedTalmud.Catalog
/-! 140a:12–13. The first flag marks birds received in exchange for birds of idol worship, the second a bird that killed a person. Rav Pappa excludes the first, since whatever one gains from an idol is like it. The flags are as before. The later answer excludes a bird that killed a person, before its sentence is complete. Its author, Ravina, is left unnamed: the catalog does not yet separate the two Amoraim of that name. -/
namespace Talmud.BirdsExchangedForIdolsAndBirdsThatKilled
open Catalog

def paragraph12 : List String := ["רב", "פפא", "אמר", "לצפורים", "שהחליפו", "(בצפורי)", "עבודה", "זרה", "דכתיב", "(דברים", "ז,", "כו)", "והיית", "חרם", "כמוהו", "כל", "מה", "שאתה", "מהייה", "הימנו", "כמוהו", "למאי", "אי", "לשילוח", "לא", "אמרה", "תורה", "שלח", "לתקלה", "אלא", "לשחיטה"]
def paragraph13 : List String := ["רבינא", "אמר", "הכא", "במאי", "עסקינן", "בעוף", "שהרג", "את", "הנפש", "היכי", "דמי", "אי", "דגמר", "דינא", "בר", "קטלא", "הוא", "אלא", "קודם", "גמר", "דינא", "ולמאי", "אי", "לשילוח", "בעי", "לאתויי", "לבי", "דינא", "וקיומי", "(דברים", "יג,", "ו)", "ובערת", "הרע", "מקרבך", "אלא", "לשחיטה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev kosherExcludes (exchangedForIdol killedPerson : Bool) : Bool := exchangedForIdol || killedPerson

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["רב", "פפא", "אמר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 12).take 9 = ["והיית", "חרם", "כמוהו", "כל", "מה", "שאתה", "מהייה", "הימנו", "כמוהו"]) ∧
    (kosherExcludes true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 36).take 4 = ["בעוף", "שהרג", "את", "הנפש"]) ∧
    (kosherExcludes e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BirdsExchangedForIdolsAndBirdsThatKilled
