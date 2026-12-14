import VerifiedTalmud.Catalog
/-! 5a:10–11. The first flag marks the shared wording that grounds the analogy. Zavda bar Levi, who transmits the teaching in the next paragraph, has no catalog entry. The second flag marks excision in the source verse. -/
namespace Talmud.VerbalAnalogyNotLight
open Catalog

def paragraph10 : List String := ["א\"ר", "ינאי", "לעולם", "אל", "תהי", "גזירה", "שוה", "קלה", "בעיניך", "שהרי", "פיגול", "אחד", "מגופי", "תורה", "ולא", "לימדו", "הכתוב", "אלא", "מגזירה", "שוה"]
def paragraph11 : List String := ["דאמר", "רבי", "יוחנן", "תני", "זבדא", "בר", "לוי", "נאמר", "להלן", "(ויקרא", "יט,", "ח)", "ואוכליו", "עונו", "ישא", "ונאמר", "כאן", "(ויקרא", "ז,", "יח)", "והנפש", "האוכלת", "ממנו", "עונה", "תשא", "מה", "להלן", "כרת", "אף", "כאן", "כרת"]

def words : List String := paragraph10 ++ paragraph11
abbrev taught (sharedWording karetThere : Bool) := sharedWording && karetThere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 1).take 1 = ["ינאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 6 = ["ולא", "לימדו", "הכתוב", "אלא", "מגזירה", "שוה"]) ∧
    (taught false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 6 = ["מה", "להלן", "כרת", "אף", "כאן", "כרת"]) ∧
    (taught true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.VerbalAnalogyNotLight
