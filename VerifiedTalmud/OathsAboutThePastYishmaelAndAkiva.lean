import VerifiedTalmud.Catalog
/-! 25a:8–10. The first flag selects Rabbi Yishmael’s view; the second says the oath concerns the future. Rabbi Yishmael reads “to do evil or to do good” as limiting liability to oaths about the future. The reply, given by Rabbi Akiva (abbreviated ר"ע in the text and so not listed among the people), extends the amplification to oaths about the past as well, so liability does not depend on the second flag. -/
namespace Talmud.OathsAboutThePastYishmaelAndAkiva
open Catalog

def paragraph8 : List String := ["ר'", "ישמעאל", "אומר", "אינו", "חייב", "אלא", "על", "העתיד", "לבא", "שנאמר", "(ויקרא", "ה,", "ד)", "להרע", "או", "להיטיב"]
def paragraph9 : List String := ["אמר", "לו", "ר\"ע", "א\"כ", "אין", "לי", "אלא", "דברים", "שיש", "בהן", "הרעה", "והטבה", "דברים", "שאין", "בהן", "הרעה", "והטבה", "מנין"]
def paragraph10 : List String := ["אמר", "לו", "מריבוי", "הכתוב", "אמר", "לו", "אם", "ריבה", "הכתוב", "לכך", "ריבה", "הכתוב", "לכך:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev liableForUtterance (yishmaelView aboutFuture : Bool) : Bool := !yishmaelView || aboutFuture

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 3 = ["ר'", "ישמעאל", "אומר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 6 = ["אינו", "חייב", "אלא", "על", "העתיד", "לבא"]) ∧
    (liableForUtterance true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 40).take 7 = ["אם", "ריבה", "הכתוב", "לכך", "ריבה", "הכתוב", "לכך:"]) ∧
    (liableForUtterance false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OathsAboutThePastYishmaelAndAkiva
