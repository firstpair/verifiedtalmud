import VerifiedTalmud.Catalog
/-! 28b:2. To the priest. Of that watch. -/
namespace Talmud.PriestOfTheWatch
open Catalog

def words : List String := ["והתם", "מנלן", "דתניא", "(במדבר", "ה,", "ח)", "לה'", "לכהן", "קנאו", "השם", "ונתנו", "לכהן", "שבאותו", "משמר"]

abbrev watch4917 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 2 = ["לה'", "לכהן"]) ∧
    (watch4917 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["לכהן", "שבאותו", "משמר"]) ∧
    (watch4917 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestOfTheWatch
