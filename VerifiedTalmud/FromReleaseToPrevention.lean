import VerifiedTalmud.Catalog
/-! 76a:4. Formalize only the proposed inference from an age that ends an existing arrangement to a bar on initiating it then. The Rabbis’ use of that inference elsewhere precludes a blanket objection to the form of argument. Use the Rabbis’ textual condition that a vow be capable of ratification for it to be capable of annulment. An inference favoring advance annulment can fail precisely for want of this condition. -/
namespace Talmud.FromReleaseToPrevention
open Catalog

def words : List String := ["ורבנן", "לא", "דרשי", "ק\"ו", "והא", "תניא", "יכול", "ימכור", "אדם", "את", "בתו", "כשהיא", "נערה", "אמרת", "ק\"ו", "מכורה", "כבר", "יוצאה", "אינה", "מכורה", "אינו", "דין", "שלא", "תימכר"]
def context76ap3 : List String := ["ת\"ש", "אמר", "להם", "ר\"א", "ומה", "זרעים", "טמאים", "כיון", "שזרען", "בקרקע", "טהורין", "זרועין", "ועומדים", "לא", "כל", "שכן", "ש\"מ", "לא", "חיילין"]
def context76bp1 : List String := ["אין", "בעלמא", "דרשי", "ק\"ו", "ושאני", "הכא", "דאמר", "קרא", "(במדבר", "ל,", "יד)", "אישה", "יקימנו", "ואישה", "יפרנו", "את", "שבא", "לכלל", "הקם", "בא", "לכלל", "הפר", "את", "שלא", "בא", "לכלל", "הקם", "לא", "בא", "לכלל", "הפר"]


def starts (endingNow : Bool) := !endingNow
def annul (analogy canConfirm : Bool) := analogy && canConfirm

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context76ap3.drop 1).take 3 = ["אמר", "להם", "ר\"א"]) else
  false

theorem sale (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context76bp1.drop 0).take 4 = ["אין", "בעלמא", "דרשי", "ק\"ו"] ∧
     (words.drop 15).take 9 = ["מכורה", "כבר", "יוצאה", "אינה", "מכורה", "אינו", "דין", "שלא", "תימכר"]) ∧
    ((starts e || e) = true ∧ (starts e && e) = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem limit (a c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context76bp1.drop 15).take 7 = ["את", "שבא", "לכלל", "הקם", "בא", "לכלל", "הפר"] ∧
     (words.drop 0).take 4 = ["ורבנן", "לא", "דרשי", "ק\"ו"]) ∧
    (annul a c ≠ a ↔ a = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.FromReleaseToPrevention
