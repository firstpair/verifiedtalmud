import VerifiedTalmud.Catalog
/-! 17a:21–22. The five flags mark the five kinds Rabbi Elazar lists: diverse kinds, caesarean birth, tereifa, tumtum and hermaphrodite. Shmuel limits his rule to substitution. Rabbi Elazar of the mishna is left unnamed because the catalog cannot tell which Rabbi Elazar he is. The flags mark that the animal was consecrated first and that it was already tereifa then. Rabbi Meir finds the case only where it was consecrated and afterwards became tereifa; an animal tereifa from the start never receives bodily sanctity. -/
namespace Talmud.TornAfterConsecration
open Catalog

def paragraph21 : List String := ["תא", "שמע", "רבי", "אלעזר", "אומר", "הכלאים", "ויוצא", "דופן", "וטריפה", "וטומטום", "ואנדרוגינוס", "לא", "קדושין", "ולא", "מקדישין", "ואמר", "שמואל", "לא", "קדושין", "בתמורה", "ולא", "מקדישין", "לעשות", "תמורה"]
def paragraph22 : List String := ["ותניא", "אמר", "רבי", "מאיר", "וכי", "מאחר", "שאין", "קדושין", "מהיכן", "מקדישין", "אלא", "אי", "אתה", "מוצא", "אלא", "במקדיש", "בהמה", "ואח\"כ", "נטרפה", "הא", "היתה", "טרפה", "מעיקרא", "לא", "נחתא", "ליה", "קדושת", "הגוף"]

def words : List String := paragraph21 ++ paragraph22
abbrev excludedKind (diverse caesarean torn tumtum androgynous : Bool) : Bool := diverse || caesarean || torn || tumtum || androgynous
abbrev bodilySanctity (consecratedFirst tornFirst : Bool) : Bool := consecratedFirst && !tornFirst

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 4 = ["ואמר", "שמואל", "לא", "קדושין"]) else
  if p = «rabbi-meir» then decide ((words.drop 25).take 4 = ["אמר", "רבי", "מאיר", "וכי"]) else
  false

theorem textualCase (d c t u a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 6 = ["הכלאים", "ויוצא", "דופן", "וטריפה", "וטומטום", "ואנדרוגינוס"]) ∧
    (excludedKind d c t u a = false ↔ (d = false ∧ c = false ∧ t = false ∧ u = false ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> cases t <;> cases u <;> cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 47).take 5 = ["לא", "נחתא", "ליה", "קדושת", "הגוף"]) ∧
    (bodilySanctity c true = false ∧ bodilySanctity true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TornAfterConsecration
