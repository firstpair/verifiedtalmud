import VerifiedTalmud.Catalog
/-! 65a:11–12. Order the movements by the force of the objection. Under any monotone significance test that rejects bending, striking the arms also falls short. The reply assigns its acceptance to Rabbi Akiva. Use the listed substantial rites as the high endpoint. Rabbi Yoḥanan counts bodily bending. Reish Lakish assigns its inclusion to Rabbi Akiva. Compare two thresholds consistent with that disagreement. -/
namespace Talmud.WhatCountsAsAnActOfBowing
open Catalog

def paragraph11 : List String := ["בעל", "אוב", "מאי", "מעשה", "איכא", "הקשת", "זרועותיו", "הוי", "מעשה"]
def paragraph12 : List String := ["ואפילו", "לרבנן", "והתניא", "אינו", "חייב", "אלא", "על", "דבר", "שיש", "בו", "מעשה", "כגון", "זיבוח", "קיטור", "וניסוך", "והשתחואה"]

def words : List String := paragraph11 ++ paragraph12
def context65ap13 : List String := ["ואמר", "ר\"ל", "מאן", "תנא", "השתחואה", "ר\"ע", "היא", "דאמר", "לא", "בעינן", "מעשה", "ור'", "יוחנן", "אמר", "אפילו", "תימא", "רבנן", "כפיפת", "קומתו", "לרבנן", "הוי", "מעשה"]
def context65ap14 : List String := ["השתא", "לריש", "לקיש", "כפיפת", "קומתו", "לרבנן", "לא", "הוי", "מעשה", "הקשת", "זרועותיו", "דבעל", "אוב", "הוי", "מעשה"]
def context65ap15 : List String := ["כי", "קאמר", "ר\"ל", "נמי", "לר\"ע", "אבל", "לרבנן", "לא"]
inductive Motion where
  | arms | bend | service
  deriving DecidableEq
def rank : Motion → Nat
  | .arms => 1
  | .bend => 2
  | .service => 3
def enough (threshold : Nat) (m : Motion) := threshold ≤ rank m
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context65ap13.drop 1).take 1 = ["ר\"ל"]) else
  if p = «rabbi-akiva» then decide ((context65ap13.drop 5).take 1 = ["ר\"ע"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context65ap13.drop 11).take 2 = ["ור'", "יוחנן"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 9 = ["בעל", "אוב", "מאי", "מעשה", "איכא", "הקשת", "זרועותיו", "הוי", "מעשה"] ∧
     (words.drop 9).take 2 = ["ואפילו", "לרבנן"]) ∧
    (((context65ap14.drop 1).take 8 = ["לריש", "לקיש", "כפיפת", "קומתו", "לרבנן", "לא", "הוי", "מעשה"] ∧ (context65ap15.drop 4).take 4 = ["לר\"ע", "אבל", "לרבנן", "לא"]) ∧ (¬ enough t .bend → ¬ enough t .arms)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [enough, rank]
  omega

theorem consequence (m : Motion) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 13 = ["אינו", "חייב", "אלא", "על", "דבר", "שיש", "בו", "מעשה", "כגון", "זיבוח", "קיטור", "וניסוך", "והשתחואה"]) ∧
    (((context65ap13.drop 17).take 5 = ["כפיפת", "קומתו", "לרבנן", "הוי", "מעשה"] ∧ (context65ap14.drop 1).take 8 = ["לריש", "לקיש", "כפיפת", "קומתו", "לרבנן", "לא", "הוי", "מעשה"]) ∧ (¬ (enough 2 m ↔ enough 3 m) ↔ m = .bend)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> unfold enough <;> decide

end Talmud.WhatCountsAsAnActOfBowing
