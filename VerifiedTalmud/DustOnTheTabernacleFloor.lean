import VerifiedTalmud.Catalog
/-! 15b:15–17. Rule 0 is forbidden, 1 take the loose dust that is there, 2 put dust there and then take it. “That is on the floor” excludes digging, whether or not loose dust is present. With no loose dust and no digging, he prepares dust outside and brings it in (rule 2). Isi ben Yehuda reads the verse to include the floor of the Tabernacle in its later sites. -/
namespace Talmud.DustOnTheTabernacleFloor
open Catalog

def paragraph15 : List String := ["מקום", "היה", "שם", "אמה", "כו'", "תנו", "רבנן", "ומן", "העפר", "אשר", "יהיה", "יכול", "יתקן", "מבחוץ", "ויכניס"]
def paragraph16 : List String := ["תלמוד", "לומר", "בקרקע", "המשכן", "אי", "בקרקע", "המשכן", "יכול", "יחפור", "בקרדומות", "תלמוד", "לומר", "אשר", "יהיה", "הא", "כיצד", "יש", "שם", "הבא", "אין", "שם", "תן", "שם"]
def paragraph17 : List String := ["תניא", "אידך", "ומן", "העפר", "אשר", "יהיה", "וגו'", "מלמד", "שהיה", "מתקן", "מבחוץ", "ומכניס", "בקרקע", "המשכן", "איסי", "בן", "יהודה", "אומר", "להביא", "קרקע"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev dustRule (loosePresent dig : Bool) : Nat := if dig then 0 else if loosePresent then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((words.drop 52).take 3 = ["איסי", "בן", "יהודה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 22).take 3 = ["יכול", "יחפור", "בקרדומות"]) ∧
    (dustRule l true = 0) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (k : Nat) :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 45).take 5 = ["מלמד", "שהיה", "מתקן", "מבחוץ", "ומכניס"]) ∧
    (k = 2 → dustRule false false = k) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

end Talmud.DustOnTheTabernacleFloor
