import VerifiedTalmud.Catalog
/-! 22a:10–12. The flags mark the word finger and the word priesthood. Either one means the right hand. The flags mark the pinching of the burnt offering and the pinching of the sin offering. They derive the one from the other. The English also names Rabbi Yishmael, who is not in the Hebrew of this line. -/
namespace Talmud.RightHandFingerOrPriesthood
open Catalog

def paragraph10 : List String := ["ידו", "הימנית", "מדרבה", "בר", "בר", "חנה", "נפקא", "דאמר", "רבה", "בר", "בר", "חנה", "אר\"ש", "בן", "לקיש", "כל", "מקום", "שנאמר", "אצבע", "או", "כהונה", "אינה", "אלא", "ימין"]
def paragraph11 : List String := ["ואידך", "כהונה", "בעיא", "אצבע", "אצבע", "לא", "בעיא", "כהונה"]
def paragraph12 : List String := ["ותנא", "קמא", "ורבי", "אלעזר", "בר'", "שמעון", "ממול", "העורף", "מנא", "להו", "גמרי", "מליקה", "ממליקה:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev rightHand (finger priesthood : Bool) : Bool := finger || priesthood
abbrev napeDerived (pinchingBurnt pinchingSin : Bool) : Bool := pinchingBurnt && pinchingSin

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 3).take 3 = ["בר", "בר", "חנה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 1 = ["לקיש"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 34).take 2 = ["ורבי", "אלעזר"]) else
  false

theorem textualCase (f p : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 15).take 9 = ["כל", "מקום", "שנאמר", "אצבע", "או", "כהונה", "אינה", "אלא", "ימין"]) ∧
    (rightHand f p = true ↔ f = true ∨ p = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

theorem consequence (b s : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 42).take 3 = ["גמרי", "מליקה", "ממליקה:"]) ∧
    (napeDerived b s = true ↔ b = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.RightHandFingerOrPriesthood
