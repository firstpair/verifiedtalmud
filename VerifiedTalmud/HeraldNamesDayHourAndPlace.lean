import VerifiedTalmud.Catalog
/-! 43a:18–19. The first flag marks a reason for acquittal, the second the herald’s proclamation. A reason found frees him at once. Abaye adds these so that anyone who knows the witnesses were elsewhere can refute them. The flags mark the announcement of time and place and the naming of the witnesses. -/
namespace Talmud.HeraldNamesDayHourAndPlace
open Catalog

def paragraph18 : List String := ["מתני׳", "מצאו", "לו", "זכות", "פטרוהו", "ואם", "לאו", "יצא", "ליסקל", "וכרוז", "יוצא", "לפניו", "איש", "פלוני", "בן", "פלוני", "יוצא", "ליסקל", "על", "שעבר", "עבירה", "פלונית", "ופלוני", "ופלוני", "עדיו", "כל", "מי", "שיודע", "לו", "זכות", "יבא", "וילמד", "עליו:"]
def paragraph19 : List String := ["גמ׳", "אמר", "אביי", "וצריך", "למימר", "ביום", "פלוני", "ובשעה", "פלונית", "ובמקום", "פלוני", "דילמא", "איכא", "דידעי", "ואתו", "ומזים", "להו:"]

def words : List String := paragraph18 ++ paragraph19
abbrev stoned (meritFound heraldDone : Bool) := !meritFound && heraldDone
abbrev witnessesRefutable (dayHourPlaceAnnounced witnessesNamed : Bool) := dayHourPlaceAnnounced && witnessesNamed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 35).take 1 = ["אביי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 4 = ["מצאו", "לו", "זכות", "פטרוהו"]) ∧
    (stoned true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 44).take 5 = ["דילמא", "איכא", "דידעי", "ואתו", "ומזים"]) ∧
    (witnessesRefutable true true = true ∧ witnessesRefutable false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HeraldNamesDayHourAndPlace
