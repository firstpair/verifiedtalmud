import VerifiedTalmud.Catalog
/-! 5a:4–5. The first flag marks the view in the next paragraph, the second a transgression rather than a mitzva. Code 0 is going before him to the World-to-Come, 1 wrapping him and leading him to judgment, 2 being tied to him like a dog. Rabbi Yonatan here is the Amora, teacher of Rabbi Shmuel bar Naḥmani. The transgression is tied to him like a dog. The Hebrew writes the speaker as ר"א, which the English gives as Rabbi Elazar; the abbreviation is left unnamed here. -/
namespace Talmud.MitzvaPrecedesTransgressionBinds
open Catalog

def paragraph4 : List String := ["וא\"ר", "שמואל", "בר", "נחמני", "אמר", "ר'", "יונתן", "כל", "העושה", "מצוה", "אחת", "בעולם", "הזה", "מקדמתו", "והולכת", "לפניו", "לעולם", "הבא", "שנאמר", "(ישעיהו", "נח,", "ח)", "והלך", "לפניך", "צדקך", "וכבוד", "ה'", "יאספך", "וכל", "העובר", "עבירה", "אחת", "מלפפתו", "ומוליכתו", "ליום", "הדין", "שנאמר", "(איוב", "ו,", "יח)", "ילפתו", "ארחות", "דרכם", "וגו'"]
def paragraph5 : List String := ["ר\"א", "אומר", "קשורה", "בו", "ככלב", "שנאמר", "(בראשית", "לט,", "י)", "ולא", "שמע", "אליה", "לשכב", "אצלה", "להיות", "עמה", "לשכב", "אצלה", "בעוה\"ז", "להיות", "עמה", "בעוה\"ב"]

def words : List String := paragraph4 ++ paragraph5
abbrev escort (secondView transgression : Bool) : Nat := if !transgression then 0 else if secondView then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 5).take 2 = ["ר'", "יונתן"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 13).take 5 = ["מקדמתו", "והולכת", "לפניו", "לעולם", "הבא"]) ∧
    (escort v false = 0 ∧ escort false true = 1) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 46).take 3 = ["קשורה", "בו", "ככלב"]) ∧
    (escort true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MitzvaPrecedesTransgressionBinds
