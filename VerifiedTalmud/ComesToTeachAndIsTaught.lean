import VerifiedTalmud.Catalog
/-! 54a:29–31. “A man” excludes a minor offender; the one lain with may be adult or minor. The first flag is that the offender is an adult; the second that the act is lying with a male. It comes to teach about lying with a male and is found to teach about the two kinds of lying with a woman. Execution is by stoning, from “their blood is upon them”. The first flag is that the offender is an adult; the second that the act is lying with a male. -/
namespace Talmud.ComesToTeachAndIsTaught
open Catalog

def paragraph29 : List String := ["גמ׳", "זכר", "מנא", "לן", "דת\"ר", "(ויקרא", "כ,", "יג)", "איש", "פרט", "לקטן", "אשר", "ישכב", "את", "זכר", "בין", "גדול", "בין", "קטן", "משכבי", "אשה", "מגיד", "לך", "הכתוב", "ששני", "משכבות", "באשה"]
def paragraph30 : List String := ["א\"ר", "ישמעאל", "הרי", "זה", "בא", "ללמד", "ונמצא", "למד"]
def paragraph31 : List String := ["מות", "יומתו", "בסקילה", "אתה", "אומר", "בסקילה", "או", "אינו", "אלא", "באחת", "מכל", "מיתות", "האמורות", "בתורה", "נאמר", "כאן", "דמיהם", "בם", "ונאמר", "באוב", "וידעוני", "דמיהם", "בם", "מה", "להלן", "בסקילה", "אף", "כאן", "בסקילה"]

def words : List String := paragraph29 ++ paragraph30 ++ paragraph31
abbrev stoned (adult maleLying : Bool) : Bool := adult && maleLying

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 28).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 8).take 3 = ["איש", "פרט", "לקטן"]) ∧
    (stoned true true = true ∧ stoned false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 29).take 6 = ["הרי", "זה", "בא", "ללמד", "ונמצא", "למד"]) ∧
    (stoned a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ComesToTeachAndIsTaught
