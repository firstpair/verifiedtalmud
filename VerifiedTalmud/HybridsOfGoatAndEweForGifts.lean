import VerifiedTalmud.Catalog
/-! 132a:7–9. The first flag says the hybrid’s mother is a sheep (ewe), the second that Rabbi Eliezer’s view is followed. He obligates the hybrid born of a goat and a ewe; the Rabbis obligate hybrids generally. The dispute is whether “a sheep” includes a partial sheep; Rabbi Eliezer does not say so, so an offspring whose mother is not a sheep is exempt on his view while the Rabbis obligate it. -/
namespace Talmud.HybridsOfGoatAndEweForGifts
open Catalog

def paragraph7 : List String := ["תנו", "רבנן", "הזרוע", "והלחיים", "והקבה", "נוהגים", "בכלאים", "ובכוי", "רבי", "אליעזר", "אומר", "כלאים", "הבא", "מן", "העז", "ומן", "הרחל", "חייב", "במתנות", "(מן", "התייש", "ומן", "הצבייה)", "פטור", "מן", "המתנות"]
def paragraph8 : List String := ["מכדי", "קי\"ל", "דלענין", "כסוי", "הדם", "ומתנות", "לא", "משכחת", "ליה", "אלא", "בצבי", "הבא", "על", "התיישה", "ובין", "לרבי", "אליעזר", "בין", "לרבנן", "מספקא", "להו", "אי", "חוששין", "לזרע", "האב", "אי", "אין", "חוששין"]
def paragraph9 : List String := ["ובשה", "ואפילו", "מקצת", "שה", "קמיפלגי", "מר", "סבר", "שה", "ואפי'", "מקצת", "שה", "ומר", "סבר", "שה", "ואפילו", "מקצת", "שה", "לא", "אמרינן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev giftsDue (motherSheep eliezerView : Bool) : Bool := motherSheep || !eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 8 = ["כלאים", "הבא", "מן", "העז", "ומן", "הרחל", "חייב", "במתנות"]) ∧
    (giftsDue true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 65).take 8 = ["ומר", "סבר", "שה", "ואפילו", "מקצת", "שה", "לא", "אמרינן"]) ∧
    (giftsDue false true = false ∧ giftsDue false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HybridsOfGoatAndEweForGifts
