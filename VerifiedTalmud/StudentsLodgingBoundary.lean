import VerifiedTalmud.Catalog
/-! 73a:13–15. The flag records that they eat their bread in the field. The limit is measured from the study hall where they lodge. The answer appeals to what is known of the person’s preference to dwell at the eruv site. -/
namespace Talmud.StudentsLodgingBoundary
open Catalog

def paragraph13 : List String := ["בעא", "מיניה", "רב", "חייא", "בר", "אבין", "מרב", "ששת", "בני", "בי", "רב", "דאכלי", "נהמא", "בבאגא", "ואתו", "ובייתי", "בבי", "רב", "כי", "משחינן", "להו", "תחומא", "מבי", "רב", "משחינן", "להו", "או", "מבאגא", "משחינן", "להו", "אמר", "ליה", "משחינן", "מבי", "רב"]
def paragraph14 : List String := ["והרי", "נותן", "את", "עירובו", "בתוך", "אלפים", "אמה", "ואתי", "וביית", "בביתיה", "דמשחינן", "ליה", "תחומא", "מעירוביה"]
def paragraph15 : List String := ["בההוא", "אנן", "סהדי", "ובהדא", "אנן", "סהדי", "בההוא", "אנן", "סהדי", "דאי", "מיתדר", "ליה", "התם", "ניחא", "ליה", "ובהדא", "אנן", "סהדי", "דאי", "מייתו", "להו", "ריפתא", "לבי", "רב", "ניחא", "להו", "טפי"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev fromSchool (_eatsInField : Bool) := true
abbrev fromEruv (wouldDwellThere : Bool) := wouldDwellThere

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 3).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rav-sheshet» then decide ((words.drop 7).take 1 = ["ששת"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 22).take 8 = ["מבי", "רב", "משחינן", "להו", "או", "מבאגא", "משחינן", "להו"] ∧
     (words.drop 32).take 3 = ["משחינן", "מבי", "רב"]) ∧
    (fromSchool e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 36).take 6 = ["נותן", "את", "עירובו", "בתוך", "אלפים", "אמה"] ∧
     (words.drop 58).take 6 = ["דאי", "מיתדר", "ליה", "התם", "ניחא", "ליה"]) ∧
    (fromEruv w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.StudentsLodgingBoundary
