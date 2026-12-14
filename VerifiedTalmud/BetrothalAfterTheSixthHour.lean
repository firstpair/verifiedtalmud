import VerifiedTalmud.Catalog
/-! 7a:1–2. A rabbinic ban already rests on it and is treated like Torah law, so it is no longer his to nullify. Even hard Kurdish wheat, forbidden at that hour only by rabbinic law, does not effect betrothal. -/
namespace Talmud.BetrothalAfterTheSixthHour
open Catalog

def paragraph1 : List String := ["וניבטליה", "בשית", "כיון", "דאיסורא", "דרבנן", "עילויה", "כדאורייתא", "דמיא", "ולאו", "ברשותיה", "קיימא", "ולא", "מצי", "מבטיל"]
def paragraph2 : List String := ["דאמר", "רב", "גידל", "אמר", "ר'", "חייא", "בר", "יוסף", "אמר", "רב", "המקדש", "משש", "שעות", "ולמעלה", "אפילו", "בחיטי", "קורדניתא", "אין", "חוששין", "לקידושין"]

def words : List String := paragraph1 ++ paragraph2
abbrev canNullify (rabbinicBan treatedAsTorah : Bool) := !(rabbinicBan && treatedAsTorah)
abbrev betrothed (afterSixHours withLeaven : Bool) := !(afterSixHours && withLeaven)

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 15).take 2 = ["רב", "גידל"]) else
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 19).take 3 = ["חייא", "בר", "יוסף"]) else
  if p = «rav» then decide ((words.drop 22).take 3 = ["אמר", "רב", "המקדש"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 6 = ["כיון", "דאיסורא", "דרבנן", "עילויה", "כדאורייתא", "דמיא"]) ∧
    (canNullify true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 6 = ["אפילו", "בחיטי", "קורדניתא", "אין", "חוששין", "לקידושין"]) ∧
    (betrothed true l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BetrothalAfterTheSixthHour
