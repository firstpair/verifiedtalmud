import VerifiedTalmud.Catalog
/-! 7a:19–21. If she says: I am defiled, she gives up her marriage contract and leaves; only one who says she is pure is brought to the gate. The flags mark the two declarations. The first tanna has the priest uncover her heart and loosen her hair. Rabbi Yehuda says that if her heart was beautiful he did not uncover it. Flags: Rabbi Yehuda’s view, a beautiful heart. -/
namespace Talmud.SotaWhoSaysIAmPure
open Catalog

def paragraph19 : List String := ["אם", "אמרה", "טמאה", "אני", "שוברת", "כתובתה", "ויוצאת"]
def paragraph20 : List String := ["ואם", "אמרה", "טהורה", "אני", "מעלין", "אותה", "לשער", "המזרח", "שעל", "פתח", "שער", "נקנור", "ששם", "משקין", "את", "הסוטות", "ומטהרין", "את", "היולדות", "ומטהרין", "את", "המצורעין"]
def paragraph21 : List String := ["וכהן", "אוחז", "בבגדיה", "אם", "נקרעו", "נקרעו", "ואם", "נפרמו", "נפרמו", "עד", "שהוא", "מגלה", "את", "לבה", "וסותר", "את", "שערה", "רבי", "יהודה", "אומר", "אם", "היה", "לבה", "נאה", "לא", "היה", "מגלהו", "ואם", "היה", "שערה", "נאה", "לא", "היה", "סותר"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev goesToGate (saysImpure saysPure : Bool) := saysPure && !saysImpure
abbrev uncovered (yehudaView beautiful : Bool) := !(yehudaView && beautiful)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 47).take 1 = ["יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["אם", "אמרה", "טמאה", "אני", "שוברת", "כתובתה", "ויוצאת"]) ∧
    (goesToGate true p = false ∧ goesToGate false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 7 = ["אם", "היה", "לבה", "נאה", "לא", "היה", "מגלהו"]) ∧
    (uncovered true true = false ∧ uncovered false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SotaWhoSaysIAmPure
