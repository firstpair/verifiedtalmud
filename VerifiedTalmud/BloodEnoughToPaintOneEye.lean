import VerifiedTalmud.Catalog
/-! 78a:5. The first flag marks following Rabbi Shimon ben Elazar, the second an amount enough to paint one eye, the third a quarter log. The first tanna requires a quarter log. Rabbi Shimon ben Elazar makes one liable for blood enough to paint one eye, whatever the quarter-log measure. -/
namespace Talmud.BloodEnoughToPaintOneEye
open Catalog

def words : List String := ["ושאר", "כל", "המשקין", "ברביעית:", "תנו", "רבנן", "דם", "וכל", "מיני", "משקין", "ברביעית", "רבי", "שמעון", "בן", "אלעזר", "אומר", "דם", "כדי", "לכחול", "בעין", "אחת", "שכן", "כוחלין", "לברקית", "ומאי", "נינהו", "דמא", "דתרנגולת", "ברא", "רשב\"ג", "אומר", "דם", "כדי", "לכחול", "בו", "עין", "אחת", "שכן", "כוחלין", "ליארוד", "ומאי", "ניהו", "דמא", "דכרושתינא", "וסימניך", "גוא", "לגוא", "ברא", "לברא"]

abbrev liableForBlood (followsRSbE paintsOneEye quarterLog : Bool) : Bool := if followsRSbE then paintsOneEye else quarterLog

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 11).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (e q : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 6).take 5 = ["דם", "וכל", "מיני", "משקין", "ברביעית"]) ∧
    (liableForBlood false e q = q) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases q <;> decide

theorem consequence (e q : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 11).take 10 = ["רבי", "שמעון", "בן", "אלעזר", "אומר", "דם", "כדי", "לכחול", "בעין", "אחת"]) ∧
    (liableForBlood true e q = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases q <;> decide

end Talmud.BloodEnoughToPaintOneEye
