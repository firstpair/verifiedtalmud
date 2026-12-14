import VerifiedTalmud.Catalog
/-! 105a:1–3. The flags mark the change to Levites in the courtyard and his reading. Since the verse switches to Levites there, there is no duty to remove impurity from the courtyard. Rabbi Yoḥanan says both Tannaim read the same verse (II Chronicles 29:16); their names appear only in the English. The flags mark a place Levites may enter and impurity present. Priests carry it out only where Levites cannot go; where Levites can, priests no longer defile themselves. -/
namespace Talmud.PriestsAndLevitesCarryImpurity
open Catalog

def paragraph1 : List String := ["אמר", "רבי", "יוחנן", "ושניהם", "מקרא", "אחד", "דרשו", "(דברי", "הימים", "ב", "כט,", "טז)", "ויבאו", "הכהנים", "לפנימה", "בית", "ה'", "לטהר", "ויוציאו", "את", "כל", "הטומאה", "אשר", "מצאו", "בהיכל", "ה'", "לחצר", "בית", "ה'", "ויקבלו", "הלוים", "להוציא", "לנחל", "קדרון", "חוצה"]
def paragraph2 : List String := ["מר", "סבר", "מדאשתני", "בעזרה", "בלוים", "טומאה", "בעזרה", "ליכא"]
def paragraph3 : List String := ["ומר", "סבר", "עד", "היכא", "דלא", "אפשר", "בלוים", "מפקי", "כהנים", "השתא", "דאפשר", "בלוים", "תו", "לא", "מטמאי", "כהנים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mustClearCourt (leviteSwitch sbnView : Bool) := !(leviteSwitch && sbnView)
abbrev priestCarries (levitesMayEnter impurityThere : Bool) := !levitesMayEnter && impurityThere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 6 = ["מדאשתני", "בעזרה", "בלוים", "טומאה", "בעזרה", "ליכא"]) ∧
    (mustClearCourt true true = false ∧ mustClearCourt false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 7 = ["עד", "היכא", "דלא", "אפשר", "בלוים", "מפקי", "כהנים"]) ∧
    (priestCarries false true = true ∧ priestCarries true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.PriestsAndLevitesCarryImpurity
