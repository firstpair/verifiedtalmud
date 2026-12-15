import VerifiedTalmud.Catalog
/-! 83b:8–9. The first flag marks a divorce that excludes one man, the second Rabbi Yehoshua’s view. He compares the time before her second marriage to the time before her first, when she was bound to no other man; a divorce that leaves her bound is no severance. Rabbi Yehoshua is taken to be Rabbi Yehoshua ben Ḥananya. The first flag marks that she married another man, the second that this marriage ended by death or divorce. Rabbi Eliezer concedes that she is then permitted even to the man excluded. ר״א here is Rabbi Eliezer of the dispute about “except so-and-so” in this chapter, taken to be Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.ExceptSoAndSoAfterASecondMarriage
open Catalog

def paragraph8 : List String := ["ומאי", "פירכא", "דר'", "יהושע", "דתניא", "א\"ר", "יהושע", "מקיש", "קודמי", "הויה", "שניה", "לקודמי", "הויה", "ראשונה", "מה", "קודמי", "הויה", "ראשונה", "דלא", "אגידא", "באיניש", "אחרינא", "אף", "קודמי", "הויה", "שניה", "דלא", "אגידא", "באיניש", "אחרינא"]
def paragraph9 : List String := ["גופא", "מודה", "ר\"א", "במגרש", "אשתו", "ואמר", "לה", "הרי", "את", "מותרת", "לכל", "אדם", "חוץ", "מפלוני", "והלכה", "ונישאת", "לאחד", "מן", "השוק", "ונתארמלה", "או", "נתגרשה", "שמותרת", "לזה", "שנאסרה", "עליו"]

def words : List String := paragraph8 ++ paragraph9
abbrev validDivorce (excludesOne yehoshua : Bool) : Bool := !(excludesOne && yehoshua)
abbrev permittedAfter (marriedOther endedMarriage : Bool) : Bool := marriedOther && endedMarriage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 3 = ["דר'", "יהושע", "דתניא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 31).take 3 = ["מודה", "ר\"א", "במגרש"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 7 = ["מקיש", "קודמי", "הויה", "שניה", "לקודמי", "הויה", "ראשונה"]) ∧
    (validDivorce true true = false ∧ validDivorce false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 52).take 4 = ["שמותרת", "לזה", "שנאסרה", "עליו"]) ∧
    (permittedAfter true true = true ∧ permittedAfter false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExceptSoAndSoAfterASecondMarriage
