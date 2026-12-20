import VerifiedTalmud.Catalog
/-! 57a:1, 57a:2. In Rabbi Akiva’s report of the responses from Rabbi Eliezer and Rabbi Yehoshua, isolate a restriction on an inference whose starting rule is transmitted. A sound comparison by itself cannot bypass that restriction. Order the coordinates as the bone rule and the quarter-log rule. The cited baraita selects the former as received and the latter as proposed by inference. It does not establish the conclusion of that inference. -/
namespace Talmud.TraditionAndTheDirectionOfInference
open Catalog

def paragraph1 : List String := ["גמ׳", "איבעיא", "להו", "עצם", "כשעורה", "הלכה", "ורביעית", "דם", "קל", "וחומר", "ואין", "דנין", "קל", "וחומר", "מהלכה"]
def paragraph2 : List String := ["או", "דלמא", "רביעית", "דם", "הלכה", "ועצם", "כשעורה", "קל", "וחומר", "ואין", "דנין", "קל", "וחומר", "מהלכה", "ת\"ש", "עצם", "כשעורה", "הלכה", "ורביעית", "דם", "קל", "וחומר", "ואין", "דנין", "קל", "וחומר", "מהלכה:"]
def context56bp14 : List String := ["מתני׳", "אר\"ע", "דנתי", "לפני", "רבי", "אליעזר", "מה", "אם", "עצם", "כשעורה", "שאינו", "מטמא", "אדם", "באהל", "הנזיר", "מגלח", "על", "מגעו", "ועל", "משאו", "רביעית", "דם", "שהוא", "מטמא", "אדם", "באהל", "אינו", "דין", "שיהא", "הנזיר", "מגלח", "על", "מגעה", "ועל", "משאה"]
def context56bp15 : List String := ["אמר", "לי", "מה", "זה", "עקיבא", "אין", "דנין", "כאן", "מק\"ו", "וכשבאתי", "והרציתי", "דברים", "לפני", "רבי", "יהושע", "אמר", "לי", "יפה", "אמרת", "אלא", "כן", "אמרו", "הלכה:"]
def words : List String := paragraph1 ++ paragraph2

def permittedInference (fromTradition otherwiseSound : Bool) :=
  !fromTradition && otherwiseSound
def direction (boneReceived : Bool) := (boneReceived,!boneReceived)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context56bp14.drop 1).take 2 = ["אר\"ע", "דנתי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context56bp14.drop 3).take 3 = ["לפני", "רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context56bp15.drop 12).take 3 = ["לפני", "רבי", "יהושע"]) else
  false

theorem basis (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context56bp14.drop 8).take 6 = ["עצם", "כשעורה", "שאינו", "מטמא", "אדם", "באהל"] ∧
     (context56bp15.drop 17).take 6 = ["יפה", "אמרת", "אלא", "כן", "אמרו", "הלכה:"] ∧
     (words.drop 3).take 7 = ["עצם", "כשעורה", "הלכה", "ורביעית", "דם", "קל", "וחומר"] ∧
     (words.drop 10).take 5 = ["ואין", "דנין", "קל", "וחומר", "מהלכה"]) ∧
    (permittedInference true s = false ∧ (permittedInference false s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem resolution (bone : Bool) :
    ((words.drop 15).take 9 = ["או", "דלמא", "רביעית", "דם", "הלכה", "ועצם", "כשעורה", "קל", "וחומר"] ∧
     (words.drop 29).take 8 = ["ת\"ש", "עצם", "כשעורה", "הלכה", "ורביעית", "דם", "קל", "וחומר"]) ∧
    (direction bone = (true,false) ↔ bone = true) := by
  refine ⟨by decide, ?_⟩
  cases bone <;> decide

end Talmud.TraditionAndTheDirectionOfInference
