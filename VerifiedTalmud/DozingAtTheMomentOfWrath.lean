import VerifiedTalmud.Catalog
/-! 105b:9–10. The flags mark a provoking heretic and the rule that punishing is not good even for heretics. Since the rule covers heretics too, he should not curse him. The flags mark sunrise and kings bowing to the sun with their crowns on. Then He is immediately angry, as taught in Rabbi Meir’s name. -/
namespace Talmud.DozingAtTheMomentOfWrath
open Catalog

def paragraph9 : List String := ["ההוא", "מינא", "דהוה", "בשיבבותיה", "דרבי", "יהושע", "בן", "לוי", "דהוה", "קא", "מצער", "ליה", "יומא", "חד", "נקט", "תרנגולתא", "ואסר", "ליה", "בכרעיה", "ואותיב", "אמר", "כי", "מטא", "ההוא", "שעתא", "אילטייה", "כי", "מטא", "ההוא", "שעתא", "נמנם", "אמר", "שמע", "מינה", "לאו", "אורח", "ארעא", "דכתיב", "(משלי", "יז,", "כו)", "גם", "ענוש", "לצדיק", "לא", "טוב", "אפילו", "במיני", "לא", "איבעי", "ליה", "למימר", "הכי"]
def paragraph10 : List String := ["תנא", "משמיה", "דרבי", "מאיר", "בשעה", "שהחמה", "זורחת", "והמלכים", "מניחין", "כתריהן", "על", "ראשיהן", "ומשתחוים", "לחמה", "מיד", "כועס"]

def words : List String := paragraph9 ++ paragraph10
abbrev shouldCurse (provokes evenHeretic : Bool) := provokes && !evenHeretic
abbrev wrathMoment (sunrise kingsBow : Bool) := sunrise && kingsBow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 4).take 4 = ["דרבי", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-meir» then decide ((words.drop 55).take 2 = ["דרבי", "מאיר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 41).take 5 = ["גם", "ענוש", "לצדיק", "לא", "טוב"]) ∧
    (shouldCurse p true = false ∧ shouldCurse true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 57).take 6 = ["בשעה", "שהחמה", "זורחת", "והמלכים", "מניחין", "כתריהן"]) ∧
    (wrathMoment true true = true ∧ wrathMoment s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DozingAtTheMomentOfWrath
