import VerifiedTalmud.Catalog
/-! 56b:14–15. The first flag records that the nazirite shaves for the bone, the second that blood is the stricter source because it conveys impurity in a tent. He approves the reasoning and then cites a received law. In the model a received law overrides a sound inference. -/
namespace Talmud.AkivaBloodInference
open Catalog

def paragraph14 : List String := ["מתני׳", "אר\"ע", "דנתי", "לפני", "רבי", "אליעזר", "מה", "אם", "עצם", "כשעורה", "שאינו", "מטמא", "אדם", "באהל", "הנזיר", "מגלח", "על", "מגעו", "ועל", "משאו", "רביעית", "דם", "שהוא", "מטמא", "אדם", "באהל", "אינו", "דין", "שיהא", "הנזיר", "מגלח", "על", "מגעה", "ועל", "משאה"]
def paragraph15 : List String := ["אמר", "לי", "מה", "זה", "עקיבא", "אין", "דנין", "כאן", "מק\"ו", "וכשבאתי", "והרציתי", "דברים", "לפני", "רבי", "יהושע", "אמר", "לי", "יפה", "אמרת", "אלא", "כן", "אמרו", "הלכה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev inferred (lenientCaseShaves stricterSource : Bool) := lenientCaseShaves && stricterSource
abbrev accepted (sound traditionAgainst : Bool) := sound && !traditionAgainst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 39).take 1 = ["עקיבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 48).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 6 = ["עצם", "כשעורה", "שאינו", "מטמא", "אדם", "באהל"] ∧
     (words.drop 20).take 6 = ["רביעית", "דם", "שהוא", "מטמא", "אדם", "באהל"]) ∧
    (inferred a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 52).take 6 = ["יפה", "אמרת", "אלא", "כן", "אמרו", "הלכה:"]) ∧
    (accepted true t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AkivaBloodInference
