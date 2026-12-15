import VerifiedTalmud.Catalog
/-! 65a:5–6. Rabbi Meir: some things are like a new situation and yet are not treated as new, so they may open the vow; the Sages disagree. The first flag marks Rabbi Meir, the second a change such as death or repentance. Code 1: Rav Huna, the vow became as though dependent on the thing; code 2: Rabbi Yoḥanan, they told him the dog had already died. -/
namespace Talmud.LikeNewSituationsAndTheDeadDog
open Catalog

def paragraph5 : List String := ["מתני׳", "רבי", "מאיר", "אומר", "יש", "דברים", "שהן", "כנולד", "ואינן", "כנולד", "ואין", "חכמים", "מודים", "לו", "כיצד", "אמר", "קונם", "שאני", "נושא", "את", "פלונית", "שאביה", "רע", "אמרו", "לו", "מת", "או", "שעשה", "תשובה", "קונם", "לבית", "זה", "שאני", "נכנס", "שהכלב", "רע", "בתוכו", "או", "שהנחש", "בתוכו", "אמרו", "לו", "מת", "הכלב", "או", "שנהרג", "הנחש", "הרי", "הן", "כנולד", "ואינו", "כנולד", "ואין", "חכמים", "מודים", "לו:"]
def paragraph6 : List String := ["גמ׳", "קונם", "שאני", "נכנס", "לבית", "זה", "שהכלב", "וכו'", "מת", "נולד", "הוא", "א\"ר", "הונא", "נעשה", "כתולה", "נדרו", "בדבר", "ור'", "יוחנן", "אמר", "כבר", "מת", "וכבר", "עשה", "תשובה", "קאמרי", "ליה"]

def words : List String := paragraph5 ++ paragraph6
abbrev opening (meir changed : Bool) : Bool := meir && changed
abbrev reasonOf (p : Person) : Nat := if p = «rav-huna» then 1 else if p = «rabbi-yochanan-b-napacha» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["רבי", "מאיר"]) else
  if p = «rav-huna» then decide ((words.drop 68).take 1 = ["הונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 73).take 2 = ["ור'", "יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 10 = ["יש", "דברים", "שהן", "כנולד", "ואינן", "כנולד", "ואין", "חכמים", "מודים", "לו"]) ∧
    (opening true true = true ∧ opening false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 69).take 4 = ["נעשה", "כתולה", "נדרו", "בדבר"]) ∧
    (reasonOf «rav-huna» = 1 ∧ reasonOf «rabbi-yochanan-b-napacha» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeNewSituationsAndTheDeadDog
