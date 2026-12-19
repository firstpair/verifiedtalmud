import VerifiedTalmud.Catalog
/-! 31a:6–7. Rav Naḥman compares occupying another’s sukka with occupying public land. Assume the alternative case of stolen lumber is on the builder’s own land, with the owner of the materials having a claim for value. Adopt the Rabbis’ classification of the land case as borrowing. Compare only the ownership objection and retain the common treatment of compensated timber. -/
namespace Talmud.LandOrLumberInTheStolenSukka
open Catalog

def paragraph6 : List String := ["ממאי"]
def paragraph7 : List String := ["מדקתני", "דומיא", "דרשות", "הרבים", "מה", "רשות", "הרבים", "קרקע", "לאו", "דידיה", "הוא", "סוכה", "נמי", "לאו", "קרקע", "דידיה", "הוא"]

def words : List String := paragraph6 ++ paragraph7
def context31ap3 : List String := ["אמר", "רב", "נחמן", "מחלוקת", "בשתוקף", "את", "חבירו", "והוציאו", "מסוכתו", "ורבי", "אליעזר", "לטעמיה", "דאמר", "אין", "אדם", "יוצא", "ידי", "חובתו", "בסוכתו", "של", "חבירו", "אי", "קרקע", "נגזלת", "סוכה", "גזולה", "היא", "ואי", "נמי", "קרקע", "אינה", "נגזלת", "סוכה", "שאולה", "היא"]
def context31ap5 : List String := ["אבל", "גזל", "עצים", "וסיכך", "בהן", "דברי", "הכל", "אין", "לו", "אלא", "דמי", "עצים"]
inductive Case where
  | eviction | timber | publicGround
  deriving DecidableEq
def ownsGround (c : Case) := c == .timber
def permitted (requiresOwn : Bool) (c : Case) := ownsGround c || !requiresOwn
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context31ap3.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context31ap3.drop 9).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (c : Case) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 1 = ["ממאי"] ∧
     (words.drop 1).take 4 = ["מדקתני", "דומיא", "דרשות", "הרבים"]) ∧
    (((context31ap5.drop 1).take 11 = ["גזל", "עצים", "וסיכך", "בהן", "דברי", "הכל", "אין", "לו", "אלא", "דמי", "עצים"]) ∧ ((ownsGround c = ownsGround .publicGround ∧ c ≠ .publicGround) ↔ c = .eviction)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Case) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 13 = ["מה", "רשות", "הרבים", "קרקע", "לאו", "דידיה", "הוא", "סוכה", "נמי", "לאו", "קרקע", "דידיה", "הוא"]) ∧
    (((context31ap5.drop 1).take 11 = ["גזל", "עצים", "וסיכך", "בהן", "דברי", "הכל", "אין", "לו", "אלא", "דמי", "עצים"]) ∧ (permitted true c ≠ permitted false c ↔ c ≠ .timber)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LandOrLumberInTheStolenSukka
