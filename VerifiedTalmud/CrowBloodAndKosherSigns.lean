import VerifiedTalmud.Catalog
/-! 10b:5–7. The flags mark that we follow Rabbi Eliezer and that the slaughterer had intent. For Rabbi Eliezer the blood always prepares, even the animal itself; otherwise intent is needed. He is taken to be Rabbi Eliezer ben Hyrcanus. The flags mark that the crow has kosher signs and that it was slaughtered. Rabbi Shimon gives the signs as the reason. Rabbi Shimon of the baraita is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.CrowBloodAndKosherSigns
open Catalog

def paragraph5 : List String := ["ואתא", "רבי", "אליעזר", "למימר", "דם", "שחיטה", "לעולם", "מכשיר", "ואפי'", "לגופיה", "נמי", "לא", "בעי", "מחשבה"]
def paragraph6 : List String := ["ממאי", "דילמא", "טעמא", "דר'", "אליעזר", "התם", "דשאני", "עורב", "הואיל", "ויש", "בו", "סימני", "טהרה"]
def paragraph7 : List String := ["ומנלן", "דסימני", "טהרה", "מילתא", "היא", "דקתני", "עלה", "דההיא", "א\"ר", "שמעון", "מה", "טעם", "הואיל", "ויש", "בו", "סימני", "טהרה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev bloodPreparesItself (eliezerView hadIntent : Bool) : Bool := eliezerView || hadIntent
abbrev crowSusceptible (kosherSigns slaughtered : Bool) : Bool := kosherSigns && slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["רבי", "אליעזר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 36).take 1 = ["שמעון"]) else
  false

theorem textualCase (e i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 4 = ["דם", "שחיטה", "לעולם", "מכשיר"]) ∧
    (bloodPreparesItself e i = true ↔ e = true ∨ i = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

theorem consequence (k s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 37).take 7 = ["מה", "טעם", "הואיל", "ויש", "בו", "סימני", "טהרה"]) ∧
    (crowSusceptible k s = true ↔ k = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.CrowBloodAndKosherSigns
