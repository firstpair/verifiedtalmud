import VerifiedTalmud.Catalog
/-! 71a:18–20. The first flag marks eating as against other benefit, the second a deliberate violation. Rabbi Ḥiyya’s reading of “it is holy” compares the products of Shabbat labor to consecrated food, which may not be eaten. “To you” leaves benefit permitted, and “those who profane it shall die” limits the comparison to deliberate violation, so neither benefit nor the product of an unwitting act is forbidden. -/
namespace Talmud.ShabbatProductEatenNotBenefit
open Catalog

def paragraph18 : List String := ["מ\"ט", "דר'", "יוחנן", "הסנדלר", "כדדריש", "רבי", "חייא", "אפיתחא", "דבי", "נשיאה", "(שמות", "לא,", "יד)", "ושמרתם", "את", "השבת", "כי", "קדש", "היא", "לכם", "מה", "קדש", "אסור", "באכילה", "אף", "מעשה", "שבת", "אסורין", "באכילה"]
def paragraph19 : List String := ["אי", "מה", "קדש", "אסור", "בהנאה", "אף", "מעשה", "שבת", "אסור", "בהנאה", "ת\"ל", "לכם", "שלכם", "יהא"]
def paragraph20 : List String := ["יכול", "אפילו", "בשוגג", "ת\"ל", "(שמות", "לא,", "יד)", "מחלליה", "מות", "יומת", "במזיד", "אמרתי", "לך", "ולא", "בשוגג"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev forbidden (eating deliberate : Bool) := eating && deliberate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-hasandlar» then decide ((words.drop 2).take 2 = ["יוחנן", "הסנדלר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 5).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yohanan-hasandlar» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 20).take 9 = ["מה", "קדש", "אסור", "באכילה", "אף", "מעשה", "שבת", "אסורין", "באכילה"]) ∧
    (forbidden true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (e d : Bool) :
    (inPassage «rabbi-yohanan-hasandlar» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 53).take 5 = ["במזיד", "אמרתי", "לך", "ולא", "בשוגג"]) ∧
    (forbidden e false = false ∧ forbidden false d = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

end Talmud.ShabbatProductEatenNotBenefit
