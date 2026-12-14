import VerifiedTalmud.Catalog
/-! 19a:13–14. The flags record whether the seed sprouted and whether the sprouts then changed. Rain is assumed to have fallen at the first season and the fields to have been sown. The flags record sprouts that changed and sprouts that dried up entirely. The identification of Rav Naḥman as bar Yaakov follows his usual unqualified name. -/
namespace Talmud.SownButNotSprouted
open Catalog

def paragraph13 : List String := ["אמר", "רב", "יהודה", "ה\"ק", "סדר", "תעניות", "האמור", "אימתי", "בזמן", "שיצאה", "רביעה", "ראשונה", "ושניה", "ושלישית", "ולא", "ירדו", "גשמים", "אבל", "ירדו", "גשמים", "ברביעה", "ראשונה", "וזרעו", "ולא", "צמחו", "אי", "נמי", "צמחו", "וחזרו", "ונשתנו", "מתריעין", "עליהן", "מיד"]
def paragraph14 : List String := ["אמר", "רב", "נחמן", "דוקא", "נשתנו", "אבל", "יבשו", "לא", "פשיטא", "נשתנו", "תנן", "לא", "צריכא", "דאקון", "מהו", "דתימא", "אקנתא", "מילתא", "היא", "קמשמע", "לן:"]

def words : List String := paragraph13 ++ paragraph14
abbrev alarmAtOnce (sprouted changed : Bool) := !sprouted || changed
abbrev cryFor (changed dried : Bool) := changed && !dried

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 35).take 1 = ["נחמן"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 11 = ["וזרעו", "ולא", "צמחו", "אי", "נמי", "צמחו", "וחזרו", "ונשתנו", "מתריעין", "עליהן", "מיד"]) ∧
    (alarmAtOnce s c = true ↔ s = false ∨ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (c d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 36).take 5 = ["דוקא", "נשתנו", "אבל", "יבשו", "לא"]) ∧
    (cryFor c d = true ↔ c = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.SownButNotSprouted
