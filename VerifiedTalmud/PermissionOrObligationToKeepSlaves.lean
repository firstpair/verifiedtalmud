import VerifiedTalmud.Catalog
/-! 3b:1–4. The first flag marks a passage stated twice and the second that the repetition adds something new. A repeated passage is repeated only for a new point. The first flag marks the verse they shall serve you forever and the second the view of Rabbi Akiva. Rabbi Yishmael reads permission and Rabbi Akiva obligation. -/
namespace Talmud.PermissionOrObligationToKeepSlaves
open Catalog

def paragraph1 : List String := ["ורבי", "עקיבא", "א\"כ", "ליכתוב", "רחמנא", "לה", "ולישתוק", "יטמא", "למה", "לי", "ש\"מ"]
def paragraph2 : List String := ["ור'", "ישמעאל", "איידי", "דכתב", "לה", "כתב", "נמי", "יטמא", "לכדתני", "דבי", "ר'", "ישמעאל", "דתנא", "דבי", "רבי", "ישמעאל", "כל", "פרשה", "שנאמרה", "ונישנית", "לא", "נישנית", "אלא", "בשביל", "דבר", "שנתחדש", "בה"]
def paragraph3 : List String := ["(ויקרא", "כה,", "מו)", "לעולם", "בהם", "תעבודו", "רשות", "דברי", "ר'", "ישמעאל", "ר\"ע", "אומר", "חובה"]
def paragraph4 : List String := ["מאי", "טעמא", "דרבי", "ישמעאל", "איידי", "דכתיב", "(דברים", "כ,", "טז)", "לא", "תחיה", "כל", "נשמה", "איצטריך", "נמי", "למיכתב", "לעולם", "בהם", "תעבודו", "למישרי", "אחד", "מכל", "האומות", "שבא", "על", "הכנענית", "והוליד", "ממנה", "בן", "שאתה", "רשאי", "לקנותו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev repeatedForNovelty (repeated hasNewPoint : Bool) := !repeated || hasNewPoint
abbrev obligatory (forever akivaView : Bool) := forever && akivaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["ורבי", "עקיבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 24).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 4 = ["כל", "פרשה", "שנאמרה", "ונישנית"]) ∧
    (repeatedForNovelty true n = n ∧ repeatedForNovelty false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 41).take 4 = ["לעולם", "בהם", "תעבודו", "רשות"]) ∧
    (obligatory true a = a ∧ obligatory false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PermissionOrObligationToKeepSlaves
