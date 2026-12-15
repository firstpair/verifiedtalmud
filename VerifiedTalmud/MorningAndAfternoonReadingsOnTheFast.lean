import VerifiedTalmud.Catalog
/-! 31a:11. Split the text at the afternoon marker and compare the two verbs in each service. Use the final two words of the afternoon clause to distinguish the prophetic reading from the Torah portion. -/
namespace Talmud.MorningAndAfternoonReadingsOnTheFast
open Catalog

def words : List String := ["ביוה\"כ", "קורין", "(ויקרא", "טז,", "א)", "אחרי", "מות", "ומפטירין", "(ישעיהו", "נז,", "טו)", "כי", "כה", "אמר", "רם", "ונשא", "ובמנחה", "קורין", "בעריות", "ומפטירין", "ביונה"]

abbrev services := words.splitOnP (· == "ובמנחה")
abbrev readings (xs : List String) := xs.filter (fun w => w == "קורין" || w == "ומפטירין")

def inPassage (p : Person) : Bool :=
  if p = «jonah» then decide ((words.drop 20).take 1 = ["ביונה"]) else
  false

theorem textualCase  :
    (inPassage «jonah» = true ∧
     (words.drop 0).take 2 = ["ביוה\"כ", "קורין"] ∧
     (words.drop 5).take 3 = ["אחרי", "מות", "ומפטירין"] ∧
     (words.drop 16).take 5 = ["ובמנחה", "קורין", "בעריות", "ומפטירין", "ביונה"]) ∧
    (services.map readings = [["קורין","ומפטירין"],["קורין","ומפטירין"]]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jonah» = true ∧
     (words.drop 19).take 2 = ["ומפטירין", "ביונה"]) ∧
    (services.getLast?.map (List.drop 2) = some ["ומפטירין","ביונה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MorningAndAfternoonReadingsOnTheFast
