import VerifiedTalmud.Catalog
/-! 16b:16. The flags mark Rabbi Eliezer’s view and that the produce is demai. ר"א is read as Rabbi Eliezer because the ruling is Mishna Demai 4:3, where he says it, and the English agrees. The flags mark that Rabbi Eliezer requires naming and that the Sages do. Rav Yosef finds the two tanna’im on opposite sides, so the question is a dispute only when their answers differ. -/
namespace Talmud.NamingThePoorTitheOfDemai
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "כתנאי", "ר\"א", "אומר", "אין", "צריך", "לקרות", "את", "השם", "על", "מעשר", "עני", "של", "דמאי", "וחכ\"א"]

abbrev mustName (eliezerView demai : Bool) : Bool := !(eliezerView && demai)
abbrev tannaiticDispute (eliezerHolds sagesHold : Bool) : Bool := eliezerHolds != sagesHold

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "כתנאי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 3 = ["ר\"א", "אומר", "אין"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 10 = ["אין", "צריך", "לקרות", "את", "השם", "על", "מעשר", "עני", "של", "דמאי"]) ∧
    (mustName true true = false ∧ mustName false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["אמר", "רב", "יוסף", "כתנאי"]) ∧
    (tannaiticDispute false true = true ∧ tannaiticDispute a a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NamingThePoorTitheOfDemai
