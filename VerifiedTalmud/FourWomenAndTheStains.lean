import VerifiedTalmud.Catalog
/-! 3a:17–18. The flag marks Rabbi Eliezer’s view, the number the kinds of women considered. For him only four kinds of women have their time suffice; Shammai says all women, hence the mishna’s “all”. The first flag marks a blood stain, the second Shammai’s view. Abaye says Shammai concedes that a stain makes her impure retroactively, since its source is unknown. -/
namespace Talmud.FourWomenAndTheStains
open Catalog

def paragraph17 : List String := ["וליתני", "נשים", "לאפוקי", "מדרבי", "אליעזר", "דא\"ר", "אליעזר", "ארבע", "נשים", "ותו", "לא", "קמ\"ל", "כל", "הנשים"]
def paragraph18 : List String := ["והאיכא", "כתמים", "לימא", "תנן", "כתמים", "דלא", "כשמאי", "אמר", "אביי", "מודה", "שמאי", "בכתמים", "מ\"ט", "בצפור", "לא", "נתעסקה", "בשוק", "של", "טבחים", "לא", "עברה", "האי", "דם", "מהיכא", "אתי"]

def words : List String := paragraph17 ++ paragraph18
abbrev timeSuffices (eliezerView : Bool) (women : Nat) : Nat := if eliezerView then 4 else women
abbrev retroactive (stain shammaiView : Bool) : Bool := stain || !shammaiView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["מדרבי", "אליעזר"]) else
  if p = «abaye» then decide ((words.drop 21).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 4 = ["ארבע", "נשים", "ותו", "לא"]) ∧
    (timeSuffices true 10 = 4 ∧ timeSuffices false 10 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 3 = ["מודה", "שמאי", "בכתמים"]) ∧
    (retroactive true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FourWomenAndTheStains
