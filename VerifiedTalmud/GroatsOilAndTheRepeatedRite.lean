import VerifiedTalmud.Catalog
/-! 19b:1. Following the discussion of the meal offering, test the two specified materials in Shmuel’s formulation against a separate repeated rite. The latter cannot compensate for a missing ingredient. Use the initial contrast with Rav in the following paragraph. Only an omitted repeated rite with both named ingredients already present can separate these tests. -/
namespace Talmud.GroatsOilAndTheRepeatedRite
open Catalog

def words : List String := ["גרש", "ושמן", "מעכבין", "ואין", "דבר", "אחר", "מעכב"]

def context19ap22 : List String := ["שאני", "התם", "דאמר", "קרא", "(ויקרא", "ב,", "טז)", "מגרשה", "ומשמנה"]
def context19bp2 : List String := ["גופא", "אמר", "רב", "כל", "מקום", "שהחזיר", "לך", "הכתוב", "בתורה", "מנחה", "אינו", "אלא", "לעכב", "ושמואל", "אמר", "גרש", "ושמן", "מעכבין", "ואין", "דבר", "אחר", "מעכב", "ולשמואל", "אע\"ג", "דתנא", "ביה", "קרא", "לא", "מעכבא", "ליה"]
def meets (rav groats oil repeatedDone : Bool) :=
  groats && oil && (!rav || repeatedDone)
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context19bp2.drop 1).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((context19bp2.drop 13).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (g o r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["גרש", "ושמן", "מעכבין"]) ∧
    (((context19ap22.drop 7).take 2 = ["מגרשה", "ומשמנה"]) ∧ (meets false g o r = true ↔ g = true ∧ o = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases o <;> cases r <;> decide

theorem consequence (g o r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 4 = ["ואין", "דבר", "אחר", "מעכב"]) ∧
    (((context19ap22.drop 7).take 2 = ["מגרשה", "ומשמנה"] ∧ (context19bp2.drop 3).take 10 = ["כל", "מקום", "שהחזיר", "לך", "הכתוב", "בתורה", "מנחה", "אינו", "אלא", "לעכב"]) ∧ (meets false g o r ≠ meets true g o r ↔ g = true ∧ o = true ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases o <;> cases r <;> decide

end Talmud.GroatsOilAndTheRepeatedRite
