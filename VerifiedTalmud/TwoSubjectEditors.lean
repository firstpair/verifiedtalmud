import VerifiedTalmud.Catalog
/-! 4a:11. Rav Yosef resolves the apparent incompatibility by a division of authorities between subjects. -/
namespace Talmud.TwoSubjectEditors
open Catalog

def words : List String := ["בידיעות", "נסיב", "לה", "כרבי", "ישמעאל", "בשבועות", "נסיב", "לה", "כר\"ע"]

inductive Topic where | awareness | oath deriving DecidableEq
def reports (p editor : Person) (t : Topic) : Option Person :=
  if p = «rav-yosef-b-chiyya» ∧ editor = «rabi» then some (match t with | .awareness => «rabbi-yishmael-b-elisha» | .oath => «rabbi-akiva») else none
theorem assignment : reports «rav-yosef-b-chiyya» «rabi» .awareness = some «rabbi-yishmael-b-elisha» ∧
    reports «rav-yosef-b-chiyya» «rabi» .oath = some «rabbi-akiva» ∧ words.take 5 = ["בידיעות","נסיב","לה","כרבי","ישמעאל"] := by decide
theorem noSingle (p : Person) : ¬ ∀ t, reports «rav-yosef-b-chiyya» «rabi» t = some p := by
  intro h
  have bad := (h .awareness).trans (h .oath).symm
  exact (by decide : reports «rav-yosef-b-chiyya» «rabi» .awareness ≠ reports «rav-yosef-b-chiyya» «rabi» .oath) bad

end Talmud.TwoSubjectEditors
