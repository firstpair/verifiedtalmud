import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 104a:11–14. The first flag marks the right foot and the second learning foot from the leper. Ulla says the Rabbis learn foot from the leper, where it is the right. The first flag marks a free verbal analogy and the second one open to refutation. Ear-ear is free and holds; foot-foot is not, and the leper case is refuted by cedar wood, hyssop and scarlet. Rav Yitzḥak bar Yosef in the name of Rabbi Yoḥanan reverses the positions instead. -/
namespace Talmud.RightFootForHalitza
open Catalog

def paragraph11 : List String := ["בשמאל", "חליצתה", "כו':", "מ\"ט", "דרבנן", "אמר", "עולא", "ילפינן", "רגל", "(ויקרא", "יד,", "יד)", "רגל", "ממצורע", "מה", "להלן", "דימין", "אף", "כאן", "דימין"]
def paragraph12 : List String := ["ורבי", "אלעזר", "לא", "יליף", "רגל", "רגל", "ממצורע", "והתניא", "ר\"א", "אומר", "מנין", "לרציעה", "שהיא", "באזן", "הימנית", "נאמר", "כאן", "אזן", "ונאמר", "להלן", "אזן", "מה", "להלן", "ימין", "אף", "כאן", "ימין"]
def paragraph13 : List String := ["אמר", "רב", "יצחק", "בר", "יוסף", "אמר", "ר'", "יוחנן", "מוחלפת", "השיטה"]
def paragraph14 : List String := ["רבא", "אמר", "לעולם", "לא", "תיפוך", "אזן", "אזן", "מופני", "רגל", "רגל", "לא", "מופני"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev validFoot (rightFoot learnsFromLeper : Bool) := rightFoot || !learnsFromLeper
abbrev analogyHolds (free refutable : Bool) := free || !refutable

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 5).take 2 = ["אמר", "עולא"]) else
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 48).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 54).take 3 = ["יוחנן", "מוחלפת", "השיטה"]) else
  if p = «rava» then decide ((words.drop 57).take 3 = ["רבא", "אמר", "לעולם"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((paragraph12.drop 0).take 2 = ["ורבי", "אלעזר"]) else
  false

theorem textualCase (l : Bool) :
    (participant «rabbi-elazar-b-shamua» = true) ∧
    ((inPassage «ulla» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 2 = ["ילפינן", "רגל"]) ∧
    (validFoot false true = false ∧ validFoot true l = true ∧ validFoot false false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (r : Bool) :
    (participant «rabbi-elazar-b-shamua» = true) ∧
    ((inPassage «ulla» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 62).take 7 = ["אזן", "אזן", "מופני", "רגל", "רגל", "לא", "מופני"]) ∧
    (analogyHolds true r = true ∧ analogyHolds false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RightFootForHalitza
