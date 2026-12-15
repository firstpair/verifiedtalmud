import VerifiedTalmud.Catalog
/-! 23b:3–5. The first flag says a lighter prohibition would fall on a severe one, the second that the items are sacrificial. In general it does not. From “all the fat is the Lord’s” he includes the sacrificial parts of lesser offerings in misuse: misuse, punishable by death, takes effect on the fat, a karet prohibition. With sacrifices the verse reveals an exception. -/
namespace Talmud.MisuseOverTheFatProhibition
open Catalog

def paragraph3 : List String := ["תדע", "שכן", "הוא", "דהא", "רבי", "סבירא", "ליה", "איסור", "חל", "על", "איסור", "(ואימא)", "וה\"מ", "איסור", "חמור", "על", "איסור", "קל", "אבל", "איסור", "קל", "חל", "על", "איסור", "והוא", "איסור", "חמור", "לא", "ובקדשים", "שמעינן", "ליה", "דאמר", "איסור", "קל", "על", "איסור", "חמור", "נמי", "חייל"]
def paragraph4 : List String := ["דהא", "איסור", "מעילה", "קל", "הוא", "מיתה", "ואיסור", "קדשים", "איסור", "חמור", "כרת", "ואתי", "איסור", "מיתה", "חייל", "על", "איסור", "כרת"]
def paragraph5 : List String := ["דתניא", "רבי", "אומר", "(ויקרא", "ג,", "טז)", "כל", "חלב", "לה'", "לרבות", "אימורי", "קדשים", "קלים", "למעילה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev takesEffect (lighterOnSevere inSacrifices : Bool) : Bool := !lighterOnSevere || inSacrifices

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 57).take 3 = ["דתניא", "רבי", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 18).take 10 = ["אבל", "איסור", "קל", "חל", "על", "איסור", "והוא", "איסור", "חמור", "לא"]) ∧
    (takesEffect true false = false ∧ takesEffect false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 50).take 7 = ["ואתי", "איסור", "מיתה", "חייל", "על", "איסור", "כרת"]) ∧
    (takesEffect true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.MisuseOverTheFatProhibition
