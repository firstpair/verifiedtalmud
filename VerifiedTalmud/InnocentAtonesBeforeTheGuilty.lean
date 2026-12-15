import VerifiedTalmud.Catalog
/-! 43b:7–8. The flags mark the second confession over his bull and a confession that includes the priests. Only the second one names the children of Aaron; the first covers himself and his household. The flags mark that he has already gained atonement and that he now atones for others. The school of Rabbi Yishmael: better an innocent one atone for the guilty than a guilty one for the guilty, so he atones for others only after his own atonement. -/
namespace Talmud.InnocentAtonesBeforeTheGuilty
open Catalog

def paragraph7 : List String := ["בא", "לו", "אצל", "פרו", "שניה", "מ\"ש", "בוידוי", "ראשון", "דלא", "אמר", "ובני", "אהרן", "עם", "קדושך", "ומ\"ש", "בוידוי", "שני", "דאמר", "ובני", "אהרן", "עם", "קדושך"]
def paragraph8 : List String := ["תנא", "דבי", "ר'", "ישמעאל", "כך", "היא", "מדת", "הדין", "נותנת", "מוטב", "יבא", "זכאי", "ויכפר", "על", "החייב", "ואל", "יבא", "חייב", "ויכפר", "על", "החייב"]

def words : List String := paragraph7 ++ paragraph8
abbrev mentionsPriests (secondConfession includesPriests : Bool) := !includesPriests || secondConfession
abbrev mayAtoneForOthers (selfAtoned forOthers : Bool) := !forOthers || selfAtoned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 24).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 8 = ["ומ\"ש", "בוידוי", "שני", "דאמר", "ובני", "אהרן", "עם", "קדושך"]) ∧
    (mentionsPriests true p = true ∧ mentionsPriests false true = false ∧ mentionsPriests s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (s o : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 31).take 6 = ["מוטב", "יבא", "זכאי", "ויכפר", "על", "החייב"]) ∧
    (mayAtoneForOthers false true = false ∧ mayAtoneForOthers true o = true ∧ mayAtoneForOthers s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.InnocentAtonesBeforeTheGuilty
