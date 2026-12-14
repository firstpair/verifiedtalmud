import VerifiedTalmud.Catalog
/-! 17b:8–10. The first flag selects Rabbi Yehuda’s view, the second says the liquids are impure. The Gemara asks whether he then holds that impure liquids defile vessels by Torah law. The first flag says the impurity came through liquids, the second that the exterior is impure. Through liquids the exterior does not defile the interior; through a creeping animal it does. -/
namespace Talmud.InteriorAndExteriorOfCushions
open Catalog

def paragraph8 : List String := ["אמר", "מר", "רבי", "יהודה", "אומר", "לכל", "טמא", "למימרא", "דסבר", "רבי", "יהודה", "טומאת", "משקין", "לטמא", "טומאת", "כלים", "דאוריית'"]
def paragraph9 : List String := ["והתנן", "כל", "הכלים", "שיש", "להן", "אחורים", "ותוך", "כגון", "הכרים", "והכסתות", "והשקין", "והמרצופין", "נטמא", "תוכו", "נטמא", "גבו", "נטמא", "גבו", "לא", "נטמא", "תוכו"]
def paragraph10 : List String := ["א\"ר", "יהודה", "במה", "דברים", "אמורים", "שנטמאו", "מחמת", "משקין", "אבל", "נטמאו", "מחמת", "שרץ", "נטמא", "תוכו", "נטמא", "גבו", "נטמא", "גבו", "נטמא", "תוכו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev interiorFromExterior (byLiquids exteriorImpure : Bool) := exteriorImpure && !byLiquids
abbrev liquidsDefileVesselsByTorah (yehudahView impureLiquids : Bool) := yehudahView && impureLiquids

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 5 = ["אמר", "מר", "רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (y l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 10 = ["למימרא", "דסבר", "רבי", "יהודה", "טומאת", "משקין", "לטמא", "טומאת", "כלים", "דאוריית'"]) ∧
    (liquidsDefileVesselsByTorah y l = true ↔ y = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases l <;> decide

theorem consequence (l e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 46).take 12 = ["אבל", "נטמאו", "מחמת", "שרץ", "נטמא", "תוכו", "נטמא", "גבו", "נטמא", "גבו", "נטמא", "תוכו"]) ∧
    (interiorFromExterior l e = true ↔ e = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

end Talmud.InteriorAndExteriorOfCushions
