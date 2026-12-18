import VerifiedTalmud.Catalog
/-! 165a:3. The flag says whether custom is followed. The Gemara asks. -/
namespace Talmud.RegionalCustomForDocuments
open Catalog

def words : List String := ["רשב\"ג", "אומר", "הכל", "כמנהג", "המדינה:", "ותנא", "קמא", "לית", "ליה", "מנהג", "מדינה"]

abbrev follows2944 (custom : Bool) : Bool := custom

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 5 = ["רשב\"ג", "אומר", "הכל", "כמנהג", "המדינה:"]) ∧
    (follows2944 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 6 = ["ותנא", "קמא", "לית", "ליה", "מנהג", "מדינה"]) ∧
    (follows2944 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RegionalCustomForDocuments
