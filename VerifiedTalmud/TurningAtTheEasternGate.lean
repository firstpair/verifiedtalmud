import VerifiedTalmud.Catalog
/-! 51b:3. Model the two directions along the axis of the procession. The celebrants reverse their eastward orientation. Count the divine reference with or without the conjunction in the two quoted responses. -/
namespace Talmud.TurningAtTheEasternGate
open Catalog

def words : List String := ["(הגיעו", "לקרקע", "תקעו", "והריעו", "ותקעו)", "היו", "תוקעין", "והולכין", "עד", "שמגיעין", "לשער", "היוצא", "ממזרח", "הגיעו", "לשער", "היוצא", "ממזרח", "הפכו", "פניהן", "ממזרח", "למערב", "ואמרו", "אבותינו", "שהיו", "במקום", "הזה", "אחוריהם", "אל", "ההיכל", "ופניהם", "קדמה", "ומשתחוים", "קדמה", "לשמש", "ואנו", "ליה", "עינינו", "ר'", "יהודה", "אומר", "היו", "שונין", "ואומרין", "אנו", "ליה", "וליה", "עינינו:"]

abbrev turn1284 (east : Bool) := !east
abbrev mentions1284 (line : List String) := (line.filter fun w => w == "ליה" || w == "וליה").length

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 38).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 8 = ["הגיעו", "לשער", "היוצא", "ממזרח", "הפכו", "פניהן", "ממזרח", "למערב"]) ∧
    (turn1284 true = false ∧ turn1284 (turn1284 true) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 3 = ["ואנו", "ליה", "עינינו"] ∧
     (words.drop 43).take 4 = ["אנו", "ליה", "וליה", "עינינו:"]) ∧
    (mentions1284 ["ואנו", "ליה", "עינינו"] = 1 ∧ mentions1284 ["אנו", "ליה", "וליה", "עינינו:"] = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TurningAtTheEasternGate
