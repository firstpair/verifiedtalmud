import VerifiedTalmud.Catalog
/-! 26a:9–10. When other women stand over her, but not when she is alone with him. The first flag is that others are present; the second follows Rabbi Meir. She could smear poison on the outside of her breast and kill the child, so even with others present it is forbidden. -/
namespace Talmud.GentileWetNurseWithOthersPresent
open Catalog

def paragraph9 : List String := ["בת", "ישראל", "לא", "תניק:", "ת\"ר", "בת", "ישראל", "לא", "תניק", "בנה", "של", "עובדת", "כוכבים", "מפני", "שמגדלת", "בן", "לעבודת", "כוכבים", "ועובדת", "כוכבים", "לא", "תניק", "את", "בנה", "של", "בת", "ישראל", "מפני", "שחשודה", "על", "שפיכות", "דמים", "דברי", "ר\"מ", "וחכ\"א", "עובדת", "כוכבים", "מניקה", "את", "בנה", "של", "בת", "ישראל", "בזמן", "שאחרות", "עומדות", "על", "גבה", "אבל", "לא", "בינו", "לבינה", "ורבי", "מאיר", "אומר", "אפילו", "אחרות", "עומדות", "על", "גבה", "נמי", "לא", "דזימנין", "דשייפא", "ליה", "סמא", "לדד", "מאבראי", "וקטלא", "ליה"]
def paragraph10 : List String := ["וצריכא", "דאי", "אשמעינן", "מילדת", "בההיא", "קאמרי", "רבנן", "דשרי", "דלא", "אפשר", "משום", "דאחרות", "רואות", "אותה", "אבל", "מניקה", "דאפשר", "דשייפא", "ליה", "סם", "לדד", "מאבראי", "וקטלא", "ליה", "אימא", "מודי", "ליה", "לרבי", "מאיר"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayNurse (othersPresent meirView : Bool) := othersPresent && !meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 52).take 3 = ["ורבי", "מאיר", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 43).take 9 = ["בזמן", "שאחרות", "עומדות", "על", "גבה", "אבל", "לא", "בינו", "לבינה"]) ∧
    (mayNurse a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 86).take 8 = ["דאפשר", "דשייפא", "ליה", "סם", "לדד", "מאבראי", "וקטלא", "ליה"]) ∧
    (mayNurse o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.GentileWetNurseWithOthersPresent
