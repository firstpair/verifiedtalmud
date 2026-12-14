import VerifiedTalmud.Catalog
/-! 13b:3. A true flag marks the widow called outer in Rabbi Shimon ben Pazi’s reading of the verse. This records the reading offered for Beit Shammai. It does not decide the dispute. -/
namespace Talmud.OutsideImpliesInside
open Catalog

def words : List String := ["גמ׳", "אמר", "רבי", "שמעון", "בן", "פזי", "מאי", "טעמא", "דבית", "שמאי", "דכתיב", "(דברים", "כה,", "ה)", "לא", "תהיה", "אשת", "המת", "החוצה", "לאיש", "זר", "חוצה", "מכלל", "דאיכא", "פנימית", "ואמר", "רחמנא", "לא", "תהיה"]

abbrev barred (outer : Bool) := outer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 3).take 3 = ["שמעון", "בן", "פזי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     (words.drop 21).take 4 = ["חוצה", "מכלל", "דאיכא", "פנימית"]) ∧
    (barred a ≠ barred b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     (words.drop 14).take 7 = ["לא", "תהיה", "אשת", "המת", "החוצה", "לאיש", "זר"]) ∧
    (barred o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OutsideImpliesInside
