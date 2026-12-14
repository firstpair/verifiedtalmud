import VerifiedTalmud.Catalog
/-! 53b:12. The first flag marks the olive, the second its crushing. Rabbi Yoḥanan applies this to Israel, who return to the good only through suffering. Rabbi Yehoshua ben Levi compares Israel to the olive whose leaves never fall; Rabbi Yoḥanan compares them to the olive that yields oil only when crushed. -/
namespace Talmud.OliveLeavesAndCrushedOil
open Catalog

def words : List String := ["אמר", "רבי", "יהושע", "בן", "לוי", "למה", "נמשלו", "ישראל", "לזית", "לומר", "לך", "מה", "זית", "אין", "עליו", "נושרין", "לא", "בימות", "החמה", "ולא", "בימות", "הגשמים", "אף", "ישראל", "אין", "להם", "בטילה", "עולמית", "לא", "בעוה\"ז", "ולא", "בעולם", "הבא", "ואמר", "רבי", "יוחנן", "למה", "נמשלו", "ישראל", "לזית", "לומר", "לך", "מה", "זית", "אינו", "מוציא", "שמנו", "אלא", "ע\"י", "כתיתה", "אף", "ישראל", "אין", "חוזרין", "למוטב", "אלא", "ע\"י", "יסורין"]

abbrev yieldsOil (isOlive crushed : Bool) := !isOlive || crushed
def simileOf (aboutOil : Bool) : Person := if aboutOil then «rabbi-yochanan-b-napacha» else «rabbi-yehoshua-b-levi»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 0).take 5 = ["אמר", "רבי", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 3 = ["ואמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 8 = ["מה", "זית", "אינו", "מוציא", "שמנו", "אלא", "ע\"י", "כתיתה"]) ∧
    (yieldsOil true false = false ∧ yieldsOil true true = true ∧ yieldsOil false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 11 = ["מה", "זית", "אין", "עליו", "נושרין", "לא", "בימות", "החמה", "ולא", "בימות", "הגשמים"]) ∧
    (simileOf false = «rabbi-yehoshua-b-levi» ∧ simileOf true = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OliveLeavesAndCrushedOil
