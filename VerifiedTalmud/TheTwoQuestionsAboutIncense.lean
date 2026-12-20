import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44a:5. Model Ḥananya’s existential claim with two classes of offenses. The school of Yishmael supplies the specific case of slander. With that case absent the first claim could still hold through some other case. Record privacy of the act and privacy of the rite separately. The text invokes the positive feature on both sides. Two public events would also agree with each other but would lack this feature. -/
namespace Talmud.TheTwoQuestionsAboutIncense
open Catalog

def words : List String := ["וקטורת", "מכפרת", "אין", "דהא", "תני", "ר'", "חנניא", "למדנו", "לקטורת", "שמכפרת", "שנאמר", "(במדבר", "יז,", "יב)", "ויתן", "את", "הקטורת", "ויכפר", "על", "העם", "ותנא", "דבי", "ר'", "ישמעאל", "על", "מה", "קטורת", "מכפרת", "על", "לשון", "הרע", "יבא", "דבר", "שבחשאי", "ויכפר", "על", "מעשה", "חשאי"]


def anyAtonement (slander other : Bool) := slander || other
def parallel (act rite : Bool) := act && rite

def inPassage (p : Person) : Bool :=
  if p = «hananya-incense-atonement» then decide ((words.drop 6).take 1 = ["חנניא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 21).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  false

theorem whatTheSecondQuestionAdds (o : Bool) :
    (inPassage «hananya-incense-atonement» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 6).take 4 = ["חנניא", "למדנו", "לקטורת", "שמכפרת"] ∧
     (words.drop 24).take 7 = ["על", "מה", "קטורת", "מכפרת", "על", "לשון", "הרע"]) ∧
    (anyAtonement true o = true ∧ (anyAtonement false o = true ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem twoKindsOfPrivacy (a r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 31).take 7 = ["יבא", "דבר", "שבחשאי", "ויכפר", "על", "מעשה", "חשאי"]) ∧
    ((parallel a true = true ↔ a = true) ∧ parallel false false = false ∧ parallel a r = parallel r a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.TheTwoQuestionsAboutIncense
