import VerifiedTalmud.Catalog
/-! 35a:1–4. The flags mark the spies’ coming back with evil counsel and the verse likening going to coming. Together they show the spies set out with evil counsel too. Slander lasts only if something true comes first. The flags mark a true opening and the falsehood after it (“but the people are strong”). Caleb then quieted the people toward Moses, as Rabba explains, after they shouted Joshua down. -/
namespace Talmud.SlanderNeedsTruthAtTheStart
open Catalog

def paragraph1 : List String := ["וילכו", "ויבאו", "א\"ר", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "מקיש", "הליכה", "לביאה", "מה", "ביאה", "בעצה", "רעה", "אף", "הליכה", "בעצה", "רעה"]
def paragraph2 : List String := ["(במדבר", "יג,", "כז)", "ויספרו", "לו", "ויאמרו", "באנו", "וגו'", "וכתיב", "אפס", "כי", "עז", "העם", "אמר", "רבי", "יוחנן", "(סימן", "אמ\"ת", "לבד\"ו", "לוי\"ה)", "משום", "ר\"מ", "כל", "לשון", "הרע", "שאין", "בו", "דבר", "אמת", "בתחילתו", "אין", "מתקיים", "בסופו"]
def paragraph3 : List String := ["(במדבר", "יג,", "ל)", "ויהס", "כלב", "את", "העם", "אל", "משה", "אמר", "רבה", "שהסיתן", "בדברים"]
def paragraph4 : List String := ["פתח", "יהושע", "דקא", "משתעי", "אמרי", "ליה", "דין", "ראש", "קטיעה", "ימלל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev wentWithEvilPlan (cameWithEvilPlan likened : Bool) := cameWithEvilPlan && likened
abbrev slanderEndures (truthAtStart falsehoodAfter : Bool) := truthAtStart && falsehoodAfter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 3 = ["א\"ר", "יוחנן", "משום"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 4 = ["רבי", "שמעון", "בן", "יוחי"]) else
  if p = «rabbi-meir» then decide ((words.drop 40).take 3 = ["משום", "ר\"מ", "כל"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 62).take 3 = ["אמר", "רבה", "שהסיתן"]) else
  if p = «caleb» then decide ((words.drop 56).take 2 = ["ויהס", "כלב"]) else
  if p = «moses» then decide ((words.drop 60).take 3 = ["אל", "משה", "אמר"]) else
  if p = «joshua» then decide ((words.drop 66).take 2 = ["פתח", "יהושע"]) else
  false

theorem textualCase (c l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «caleb» = true ∧
     inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 9).take 11 = ["מקיש", "הליכה", "לביאה", "מה", "ביאה", "בעצה", "רעה", "אף", "הליכה", "בעצה", "רעה"]) ∧
    (wentWithEvilPlan c l = true ↔ c = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «caleb» = true ∧
     inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 42).take 11 = ["כל", "לשון", "הרע", "שאין", "בו", "דבר", "אמת", "בתחילתו", "אין", "מתקיים", "בסופו"]) ∧
    (slanderEndures t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SlanderNeedsTruthAtTheStart
