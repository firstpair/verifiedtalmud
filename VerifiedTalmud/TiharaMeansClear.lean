import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38b:1–2. The first flag marks the reading of tihara as “middle”, the second that the placements concern one side. Rava bar Sheila reads it as “clearness”, as in “like the very heaven for clearness”, so the proof fails. The first flag marks remainder, the second the remainder of inner sin offerings, the third the view that such remainder is indispensable. The remainder does not invalidate the offering. -/
namespace Talmud.TiharaMeansClear
open Catalog

def paragraph1 : List String := ["מאי", "לאו", "אפלגיה", "דמזבח", "כדאמרי", "אינשי", "טהר", "טיהרא", "דיומא", "אמר", "רבא", "בר", "שילא", "לא", "אגילוייה", "דכתיב", "(שמות", "כד,", "י)", "וכעצם", "השמים", "לטוהר"]
def paragraph2 : List String := ["והאיכא", "שירים", "שירים", "לא", "מעכבי"]

def words : List String := paragraph1 ++ paragraph2
abbrev provesMiddle (tiharaIsMiddle sameSide : Bool) := tiharaIsMiddle && sameSide
abbrev invalidates (isRemainder inner strictView : Bool) := !isRemainder || (inner && strictView)

def inPassage (p : Person) : Bool :=
  if p = «rava-b-sheila» then decide ((words.drop 9).take 4 = ["אמר", "רבא", "בר", "שילא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava-b-sheila» = true ∧
     (words.drop 13).take 2 = ["לא", "אגילוייה"]) ∧
    (provesMiddle false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i v : Bool) :
    (inPassage «rava-b-sheila» = true ∧
     (words.drop 24).take 3 = ["שירים", "לא", "מעכבי"]) ∧
    (invalidates true false v = false ∧ invalidates false i v = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases v <;> decide

end Talmud.TiharaMeansClear
