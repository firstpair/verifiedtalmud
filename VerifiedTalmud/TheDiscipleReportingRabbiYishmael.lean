import VerifiedTalmud.Catalog
/-! 12b:19. The words after in the name of identify the authority. Those after said describe the unnamed disciple. Check the remaining tokens after the description. The abbreviation marks the omitted continuation. -/
namespace Talmud.TheDiscipleReportingRabbiYishmael
open Catalog

def words : List String := ["משום", "רבי", "ישמעאל", "אמר", "תלמיד", "אחד", "כו':"]

abbrev authority := (words.drop 1).take 2
abbrev reporter := (words.drop 4).take 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 3 = ["משום", "רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 6 = ["משום", "רבי", "ישמעאל", "אמר", "תלמיד", "אחד"]) ∧
    (authority = ["רבי","ישמעאל"] ∧ reporter = ["תלמיד","אחד"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 4 = ["אמר", "תלמיד", "אחד", "כו':"]) ∧
    (words.drop 6 = ["כו':"] ∧ "ישמעאל" ∉ reporter) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDiscipleReportingRabbiYishmael
