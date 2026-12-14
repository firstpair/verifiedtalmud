import VerifiedTalmud.Catalog
/-! 141a:3–4. The first flag says the straw is animal food, the second that a pillow or sheet lies on it. Otherwise it is set aside for kindling and may be moved only with the body. The flags say the press belongs to launderers, that it was already loosened before Shabbat, and that Rabbi Yehuda’s view is followed. A householder’s press may be loosened; a launderer’s may not be touched, unless, for Rabbi Yehuda, it was loosened before Shabbat. Rabbi Yehuda of the mishna is Rabbi Yehuda bar Ilai. -/
namespace Talmud.PressOfALaunderer
open Catalog

def paragraph3 : List String := ["מתני׳", "הקש", "שעל", "גבי", "המטה", "לא", "ינענענו", "בידו", "אלא", "מנענעו", "בגופו", "ואם", "היה", "מאכל", "בהמה", "או", "שהיה", "עליו", "כר", "או", "סדין", "מנענעו", "בידו"]
def paragraph4 : List String := ["מכבש", "של", "בעלי", "בתים", "מתירין", "אבל", "לא", "כובשין", "ושל", "כובסין", "לא", "יגע", "בו", "ר'", "יהודה", "אומר", "אם", "היה", "מותר", "מע\"ש", "מתיר", "את", "כולו", "ושומטו:"]

def words : List String := paragraph3 ++ paragraph4
abbrev handMayMove (animalFood covered : Bool) := animalFood || covered
abbrev mayLoosen (launderer looseBeforeShabbat yehudaView : Bool) := !launderer || (yehudaView && looseBeforeShabbat)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 6 = ["ר'", "יהודה", "אומר", "אם", "היה", "מותר"]) else
  false

theorem textualCase (a c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 6 = ["לא", "ינענענו", "בידו", "אלא", "מנענעו", "בגופו"]) ∧
    (handMayMove a c = false ↔ a = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (l b y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 5 = ["ושל", "כובסין", "לא", "יגע", "בו"]) ∧
    (mayLoosen l b y = false ↔ l = true ∧ (y = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> cases y <;> decide

end Talmud.PressOfALaunderer
