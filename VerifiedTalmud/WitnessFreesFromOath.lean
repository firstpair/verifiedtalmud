import VerifiedTalmud.Catalog
/-! 83a:1–2. The flags mark that a witness exists and that he brings the proof. Issi ben Yehuda: where there is a witness he brings proof and is exempt without an oath. The flags mark the rabbinic enactment and that he was negligent. Rabbi Ḥiyya bar Abba in Rabbi Yoḥanan’s name: the oath is a rabbinic enactment, so a porter who broke the barrel swears he was not negligent and is exempt. -/
namespace Talmud.WitnessFreesFromOath
open Catalog

def paragraph1 : List String := ["ואפילו", "במקום", "מדרון", "נמי", "התינח", "היכא", "דליכא", "ראיה", "אבל", "היכא", "דאיכא", "ראיה", "ניתי", "ראיה", "ונפטר", "דתניא", "איסי", "בן", "יהודה", "אומר", "(שמות", "כב,", "ט)", "אין", "רואה", "שבועת", "ה'", "תהיה", "בין", "שניהם", "הא", "יש", "רואה", "יביא", "ראיה", "ויפטר"]
def paragraph2 : List String := ["ור'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "שבועה", "זו", "תקנת", "חכמים", "היא", "שאם", "אי", "אתה", "אומר", "כן", "אין", "לך", "אדם", "המעביר", "חבית", "לחבירו", "ממקום", "למקום"]

def words : List String := paragraph1 ++ paragraph2
abbrev exemptByProof (witness brings : Bool) : Bool := witness && brings
abbrev porterSwears (enactment negligent : Bool) : Bool := enactment && !negligent

def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((words.drop 16).take 3 = ["איסי", "בן", "יהודה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 37).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 41).take 1 = ["יוחנן"]) else
  false

theorem textualCase (w b : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 6 = ["הא", "יש", "רואה", "יביא", "ראיה", "ויפטר"]) ∧
    (exemptByProof w b = true ↔ w = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

theorem consequence (e : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 5 = ["שבועה", "זו", "תקנת", "חכמים", "היא"]) ∧
    (porterSwears e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WitnessFreesFromOath
