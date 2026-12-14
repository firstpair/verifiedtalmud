import VerifiedTalmud.Catalog
/-! 86b:12–14. The first flag marks an act Abraham did himself, the second one done through an agent. What he did himself, God did Himself for his children: the meat, the standing, the accompanying. With the flags as above: “let a little water be fetched” was done through an agent, and the water from the rock likewise came through an agent, Moses striking it. -/
namespace Talmud.AbrahamRepaidMeasureForMeasure
open Catalog

def paragraph12 : List String := ["(בראשית", "יח,", "ז)", "ואל", "הבקר", "רץ", "אברהם", "(במדבר", "יא,", "לא)", "ורוח", "נסע", "מאת", "ה'", "ויקח", "חמאה", "וחלב", "(שמות", "טז,", "ד)", "הנני", "ממטיר", "לכם", "לחם", "מן", "השמים"]
def paragraph13 : List String := ["(בראשית", "יח,", "ח)", "והוא", "עומד", "עליהם", "תחת", "העץ", "(שמות", "יז,", "ו)", "הנני", "עומד", "לפניך", "שם", "על", "הצור", "[וגו']", "(בראשית", "יח,", "טז)", "ואברהם", "הולך", "עמם", "לשלחם", "(שמות", "יג,", "כא)", "וה'", "הולך", "לפניהם", "יומם"]
def paragraph14 : List String := ["(בראשית", "יח,", "ד)", "יוקח", "נא", "מעט", "מים", "(שמות", "יז,", "ו)", "והכית", "בצור", "ויצאו", "ממנו", "מים", "ושתה", "העם"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev repaidDirectly (himself byAgent : Bool) := himself && !byAgent

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 4).take 3 = ["הבקר", "רץ", "אברהם"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abraham» = true ∧
     (words.drop 3).take 4 = ["ואל", "הבקר", "רץ", "אברהם"]) ∧
    (repaidDirectly true false = true ∧ repaidDirectly h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    (inPassage «abraham» = true ∧
     (words.drop 68).take 7 = ["והכית", "בצור", "ויצאו", "ממנו", "מים", "ושתה", "העם"]) ∧
    (repaidDirectly false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AbrahamRepaidMeasureForMeasure
