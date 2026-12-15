import VerifiedTalmud.Catalog
/-! 127b:8–9. The first flag says the act looked suspicious, the second that the students found an innocent explanation. Judging favorably means that a suspicious act is credited only through an innocent reading. Rabbi Yehoshua (ben Ḥananya) volunteered when the scholars asked who would go. The flag says the scholars asked. -/
namespace Talmud.JudgedFavorablyByHisStudents
open Catalog

def paragraph8 : List String := ["בשעה", "שירדתי", "וטבלתי", "במה", "חשדתוני", "אמרנו", "שמא", "מפני", "טורח", "הדרך", "אירע", "קרי", "לרבי", "אמר", "להם", "העבודה", "כך", "היה", "ואתם", "כשם", "שדנתוני", "לכף", "זכות", "המקום", "ידין", "אתכם", "לכף", "זכות"]
def paragraph9 : List String := ["תנו", "רבנן", "פעם", "אחת", "הוצרך", "דבר", "אחד", "לתלמידי", "חכמים", "אצל", "מטרוניתא", "אחת", "שכל", "גדולי", "רומי", "מצויין", "אצלה", "אמרו", "מי", "ילך", "אמר", "להם", "ר'", "יהושע", "אני", "אלך"]

def words : List String := paragraph8 ++ paragraph9
abbrev favorable (suspicious innocentReading : Bool) : Bool := innocentReading || !suspicious
abbrev sent (p : Person) (asked : Bool) : Bool := asked && decide (p = «rabbi-yehoshua-b-hananyah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 50).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 8 = ["אמרנו", "שמא", "מפני", "טורח", "הדרך", "אירע", "קרי", "לרבי"]) ∧
    (favorable true i = i ∧ favorable false i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 48).take 6 = ["אמר", "להם", "ר'", "יהושע", "אני", "אלך"]) ∧
    (sent «rabbi-yehoshua-b-hananyah» true = true ∧ sent «rabbi-yehoshua-b-hananyah» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgedFavorablyByHisStudents
