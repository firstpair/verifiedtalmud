import VerifiedTalmud.Catalog
/-! 62b:20. The first flag marks that entering with shoes is forbidden, the second that the a fortiori argument is accepted; spitting, more contemptuous than shoes, is forbidden with both. The first flag marks spitting on the Temple Mount, the second that “My eyes and My heart shall be there perpetually” keeps the Presence there today; with both, it is as if one spat in His eye. -/
namespace Talmud.SpittingOnTheTempleMount
open Catalog

def words : List String := ["ורקיקה", "מקל", "וחומר:", "אמר", "רב", "ביבי", "אמר", "ר'", "יהושע", "בן", "לוי", "כל", "הרוקק", "בהר", "הבית", "בזמן", "הזה", "כאילו", "רוקק", "בבת", "עינו", "שנאמר", "(מלכים", "א", "ט,", "ג)", "והיה", "עיני", "ולבי", "שם", "כל", "הימים"]

abbrev spitForbidden (shoeForbidden aFortiori : Bool) := shoeForbidden && aFortiori
abbrev likePupil (onTempleMount presenceRemains : Bool) := onTempleMount && presenceRemains

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((words.drop 3).take 3 = ["אמר", "רב", "ביבי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 7).take 4 = ["ר'", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-bivi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 2 = ["ורקיקה", "מקל"]) ∧
    (spitForbidden true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-bivi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 17).take 4 = ["כאילו", "רוקק", "בבת", "עינו"]) ∧
    (likePupil true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SpittingOnTheTempleMount
