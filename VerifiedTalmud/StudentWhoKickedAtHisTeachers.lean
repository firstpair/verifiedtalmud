import VerifiedTalmud.Catalog
/-! 5a:6–7. The first flag marks that he wanted to live, the second that he rebelled against his teachers. Rabbi Alexandri said he could have lived had he wanted; the Gemara answers that he used to kick at his teachers, which settles his fate. The first flag marks a master who draws near to judge, the second one who is swift to testify against his slave. Rabbi Yoḥanan asked whether a slave whose master both judges and witnesses against him has any remedy; once the master is the swift witness too, hope depends on his not drawing near. -/
namespace Talmud.StudentWhoKickedAtHisTeachers
open Catalog

def paragraph6 : List String := ["איני", "והא", "ההוא", "תלמידא", "דהוה", "בשיבבותיה", "דרבי", "אלכסנדרי", "ושכיב", "אדזוטר", "ואמר", "אי", "בעי", "האי", "מרבנן", "הוה", "חיי", "ואם", "איתא", "דלמא", "מהן", "בקדושיו", "לא", "יאמין", "הוה", "ההוא", "מבעט", "ברבותיו", "הוה"]
def paragraph7 : List String := ["רבי", "יוחנן", "כי", "מטי", "להאי", "קרא", "בכי", "(מלאכי", "ג,", "ה)", "וקרבתי", "אליכם", "למשפט", "והייתי", "עד", "ממהר", "במכשפים", "ובמנאפים", "ובנשבעים", "לשקר", "ובעושקי", "שכר", "שכיר", "עבד", "שרבו", "מקרבו", "לדונו", "וממהר", "להעידו", "תקנה", "יש", "לו"]

def words : List String := paragraph6 ++ paragraph7
abbrev wouldHaveLived (wanted rebelled : Bool) : Bool := wanted && !rebelled
abbrev hasHope (judgeNear swiftWitness : Bool) : Bool := !(judgeNear && swiftWitness)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-alexandri» then decide ((words.drop 7).take 1 = ["אלכסנדרי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-alexandri» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 5 = ["הוה", "ההוא", "מבעט", "ברבותיו", "הוה"]) ∧
    (wouldHaveLived w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-alexandri» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 52).take 9 = ["עבד", "שרבו", "מקרבו", "לדונו", "וממהר", "להעידו", "תקנה", "יש", "לו"]) ∧
    (hasHope n true = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.StudentWhoKickedAtHisTeachers
