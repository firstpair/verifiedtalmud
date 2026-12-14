import VerifiedTalmud.Catalog
/-! 51b:22–23. The first flag marks vessels that were made, the second that they were used in worship; they are forbidden only once both hold. The first flag marks a gentile’s idol, the second that Rabbi Yishmael’s view is followed; Rabbi Akiva (second flag false) reverses Rabbi Yishmael, so a gentile’s idol is forbidden at once and a Jew’s only after worship. ר"ע is Rabbi Akiva. -/
namespace Talmud.IdolatrousVesselsReversed
open Catalog

def paragraph22 : List String := ["יכול", "עשאום", "ולא", "גמרום", "גמרום", "ולא", "הביאום", "הביאום", "ולא", "נשתמשו", "בהן", "יכול", "יהו", "אסורים", "ת\"ל", "אשר", "עבדו", "שם", "הגוים", "שאין", "אסורין", "עד", "שיעבדו", "מכאן", "אמרו", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "אינה", "אסורה", "עד", "שתיעבד", "ושל", "ישראל", "אסורה", "מיד", "דברי", "ר'", "ישמעאל"]
def paragraph23 : List String := ["ר\"ע", "אומר", "חילוף", "הדברים", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "אסורה", "מיד", "ושל", "ישראל", "עד", "שתיעבד"]

def words : List String := paragraph22 ++ paragraph23
abbrev forbiddenNow (gentiles yishmaelView : Bool) := if yishmaelView then !gentiles else gentiles
abbrev forbiddenAfterUse (made used : Bool) := made && used

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 38).take 3 = ["דברי", "ר'", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 41).take 2 = ["ר\"ע", "אומר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 4 = ["שאין", "אסורין", "עד", "שיעבדו"]) ∧
    (forbiddenAfterUse true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 43).take 9 = ["חילוף", "הדברים", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "אסורה", "מיד"]) ∧
    (forbiddenNow g false = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.IdolatrousVesselsReversed
