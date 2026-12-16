import VerifiedTalmud.Catalog
/-! 73a:16. The same two words mark the direction of facing in both clauses. The respondent is the first target. The respondent in turn faces the Divine Presence, so the two directions do not form a reciprocal pair. -/
namespace Talmud.OrientationDuringConsultation
open Catalog

def words : List String := ["תנו", "רבנן", "כיצד", "שואלין", "השואל", "פניו", "כלפי", "נשאל", "והנשאל", "פניו", "כלפי", "שכינה"]

abbrev asker150 := (words.drop 4).take 4
abbrev priest150 := words.drop 8

theorem textualCase  :
    ((words.drop 4).take 4 = ["השואל", "פניו", "כלפי", "נשאל"] ∧
     (words.drop 8).take 4 = ["והנשאל", "פניו", "כלפי", "שכינה"]) ∧
    ((asker150.drop 1).take 2 = ["פניו","כלפי"] ∧ (priest150.drop 1).take 2 = (asker150.drop 1).take 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["נשאל", "והנשאל", "פניו", "כלפי", "שכינה"]) ∧
    (asker150.drop 3 = ["נשאל"] ∧ priest150.drop 3 = ["שכינה"] ∧ priest150.drop 3 ≠ asker150.take 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrientationDuringConsultation
