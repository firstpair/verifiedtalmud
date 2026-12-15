import VerifiedTalmud.Catalog
/-! 28a:1–4. The first flag marks a time of obligation, the second a place of obligation. Part of the blast before dawn was not in a time of obligation, so it does not fulfill the obligation wherever it was blown. The flags are as before. Night is no time of obligation at all, but the pit is a place of obligation for those standing in it; in obligatory time, the blast then counts. -/
namespace Talmud.BlastPartlyBeforeDawnOrInThePit
open Catalog

def paragraph1 : List String := ["שמע", "מקצת", "תקיעה", "בבור", "ומקצת", "תקיעה", "על", "שפת", "הבור", "יצא", "מקצת", "תקיעה", "קודם", "שיעלה", "עמוד", "השחר", "ומקצת", "תקיעה", "לאחר", "שיעלה", "עמוד", "השחר", "לא", "יצא"]
def paragraph2 : List String := ["אמר", "ליה", "אביי", "מאי", "שנא", "התם", "דבעינא", "כולה", "תקיעה", "בחיובא", "וליכא", "הכא", "נמי", "בעינא", "כולה", "תקיעה", "בחיובא", "וליכא"]
def paragraph3 : List String := ["הכי", "השתא", "התם", "לילה", "לאו", "זמן", "חיובא", "הוא", "כלל", "הכא", "בור", "מקום", "חיובא", "הוא", "לאותן", "העומדין", "בבור"]
def paragraph4 : List String := ["למימרא", "דסבר", "רבה", "שמע", "סוף", "תקיעה", "בלא", "תחילת", "תקיעה", "יצא", "וממילא", "תחילת", "תקיעה", "בלא", "סוף", "תקיעה", "יצא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev whole (obligatoryTime obligatoryPlace : Bool) : Bool := obligatoryTime && obligatoryPlace

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 26).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 60).take 2 = ["דסבר", "רבה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 10).take 14 = ["מקצת", "תקיעה", "קודם", "שיעלה", "עמוד", "השחר", "ומקצת", "תקיעה", "לאחר", "שיעלה", "עמוד", "השחר", "לא", "יצא"]) ∧
    (whole false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 51).take 8 = ["הכא", "בור", "מקום", "חיובא", "הוא", "לאותן", "העומדין", "בבור"]) ∧
    (whole t true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BlastPartlyBeforeDawnOrInThePit
