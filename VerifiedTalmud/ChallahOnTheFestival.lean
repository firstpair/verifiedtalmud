import VerifiedTalmud.Catalog
/-! 9a:1–3. A true flag marks the view of Shmuel’s father for dough kneaded before the festival. The flag records that the portion has been designated by name. Rava uses the concession to remove the apparent conflict between father and son. -/
namespace Talmud.ChallahOnTheFestival
open Catalog

def paragraph1 : List String := ["גלגל", "עיסה", "מערב", "יום", "טוב", "מפריש", "ממנה", "חלתה", "ביום", "טוב", "אבוה", "דשמואל", "אמר", "אפילו", "גלגל", "עיסה", "מערב", "יום", "טוב", "אין", "מפריש", "ממנה", "חלתה", "ביום", "טוב"]
def paragraph2 : List String := ["לימא", "פליגא", "דשמואל", "אדאבוה", "(דשמואל)", "דאמר", "שמואל", "חלת", "חוצה", "לארץ", "אוכל", "והולך", "ואח\"כ", "מפריש"]
def paragraph3 : List String := ["אמר", "רבא", "מי", "לא", "מודה", "שמואל", "שאם", "קרא", "עליה", "שם", "שאסורה", "לזרים:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev maySeparate (fatherView : Bool) := !fatherView
abbrev forbiddenToOutsiders (named : Bool) := named

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 10).take 2 = ["אבוה", "דשמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 30).take 2 = ["דאמר", "שמואל"]) else
  if p = «rava» then decide ((words.drop 40).take 1 = ["רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 15 = ["אבוה", "דשמואל", "אמר", "אפילו", "גלגל", "עיסה", "מערב", "יום", "טוב", "אין", "מפריש", "ממנה", "חלתה", "ביום", "טוב"]) ∧
    (maySeparate f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (n : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 41).take 10 = ["מי", "לא", "מודה", "שמואל", "שאם", "קרא", "עליה", "שם", "שאסורה", "לזרים:"]) ∧
    (forbiddenToOutsiders n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ChallahOnTheFestival
