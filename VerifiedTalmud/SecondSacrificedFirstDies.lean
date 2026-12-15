import VerifiedTalmud.Catalog
/-! 22b:21–22. The first flag marks that the second offering was sacrificed, the second that the first was already slaughtered. Once the owner has atonement through the second, the first, if not yet slaughtered, is left to die. The first flag marks an animal lost when the replacement was designated, the second that another was sacrificed. On the Rabbis’ view such an animal grazes until it is blemished. -/
namespace Talmud.SecondSacrificedFirstDies
open Catalog

def paragraph21 : List String := ["המפריש", "חטאת", "והרי", "היא", "בעלת", "מום", "מוכרה", "ויביא", "בדמיה", "אחרת", "ר\"א", "בר\"ש", "אומר", "אם", "קרבה", "שניה", "עד", "שלא", "נשחטה", "תמות", "שכבר", "כיפרו", "הבעלים"]
def paragraph22 : List String := ["גמ׳", "טעמא", "דהקריב", "אחרת", "תחתיה", "הא", "לא", "הקריב", "אחרת", "תחתיה", "רועה", "מני", "רבנן", "היא", "דאמרי", "אבודה", "בשעת", "הפרשה", "רועה"]

def words : List String := paragraph21 ++ paragraph22
abbrev dies (secondSacrificed firstSlaughtered : Bool) : Bool := secondSacrificed && !firstSlaughtered
abbrev grazes (lostAtDesignation sacrificedAnother : Bool) : Bool := lostAtDesignation || !sacrificedAnother

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 10).take 2 = ["ר\"א", "בר\"ש"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 16).take 4 = ["עד", "שלא", "נשחטה", "תמות"]) ∧
    (dies true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 38).take 4 = ["אבודה", "בשעת", "הפרשה", "רועה"]) ∧
    (grazes true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SecondSacrificedFirstDies
