import VerifiedTalmud.Catalog
/-! 90a:7–8, 90a:9, 90a:10–11. After contrasting the title theories of Rabbi Meir and Rabbi Yehuda, the answer combines designation in ears with a location inside the required boundary. Test the independence of these two qualifications. Instead of changing ownership theories the proposal needs a doubtful case for each category. With the subsequent survey premise, the tithe can be doubtful but the ordinary priestly portion cannot. The survey attributed in the translation to Yoḥanan the High Priest finds ordinary teruma separated. A priestly share owed from tithe remains in doubt if the tithe itself does. -/
namespace Talmud.WhatCanRemainDoubtfullyTithed
open Catalog

def paragraph7 : List String := ["היכי", "דמי", "כגון", "שהקדימו", "בשבלין"]
def paragraph8 : List String := ["ולר'", "יהודה", "והא", "בעי", "חומה", "כגון", "שדש", "לפנים", "מחומת", "בית", "פאגי"]
def paragraph9 : List String := ["איבעית", "אימא", "לא", "קשיא", "כאן", "במעשר", "ודאי", "כאן", "במעשר", "דמאי", "השתא", "דאתית", "להכי", "תרומה", "אתרומה", "נמי", "לא", "קשיא", "כאן", "בתרומת", "ודאי", "כאן", "בתרומת", "דמאי"]
def paragraph10 : List String := ["בשלמא", "מעשר", "דמאי", "איכא", "אלא", "תרומת", "דמאי", "מי", "איכא", "והתניא", "אף", "הוא", "ביטל", "את", "הוידוי", "וגזר", "על", "הדמאי", "לפי", "ששלח", "בכל", "גבול", "ישראל", "וראה", "שלא", "היו", "מפרישין", "אלא", "תרומה", "גדולה", "בלבד"]
def paragraph11 : List String := ["אלא", "לא", "קשיא", "כאן", "בתרומת", "מעשר", "ודאי", "כאן", "בתרומת", "מעשר", "דמאי"]
def context90ap6 : List String := ["הא", "ר\"מ", "דאמר", "מעשר", "ממון", "גבוה", "הוא", "הא", "רבי", "יהודה", "דאמר", "מעשר", "שני", "ממון", "הדיוט", "הוא"]
def context90ap2 : List String := ["ורמינהי", "פרות", "המרכסות", "בתבואה", "אינו", "עובר", "משום", "בל", "תחסום", "והדשות", "בתרומה", "ומעשר", "עובר", "משום", "בל", "תחסום", "ונכרי", "הדש", "בפרתו", "של", "ישראל", "אינו", "עובר", "משום", "בל", "תחסום", "וישראל", "הדש", "בפרתו", "של", "נכרי", "עובר", "משום", "בל", "תחסום", "קשיא", "תרומה", "אתרומה", "קשיא", "מעשר", "אמעשר"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

inductive Portion where
  | tithe | primaryPriestly | priestlyFromTithe
  deriving DecidableEq
def possible (early withinWalls : Bool) := early && withinWalls
def uncertain : Portion → Bool
  | .primaryPriestly => false
  | _ => true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context90ap6.drop 8).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((context90ap6.drop 0).take 2 = ["הא", "ר\"מ"]) else
  false

theorem threshing (early inside : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 3 = ["כגון", "שהקדימו", "בשבלין"] ∧
     (words.drop 10).take 6 = ["כגון", "שדש", "לפנים", "מחומת", "בית", "פאגי"]) ∧
    ((possible early inside = true ↔ early = true ∧ inside = true) ∧ possible false true = possible true false) := by
  refine ⟨by decide, ?_⟩
  cases early <;> cases inside <;> decide

theorem alternative :
    ((context90ap2.drop 35).take 6 = ["קשיא", "תרומה", "אתרומה", "קשיא", "מעשר", "אמעשר"] ∧
     (words.drop 20).take 6 = ["כאן", "במעשר", "ודאי", "כאן", "במעשר", "דמאי"] ∧
     (words.drop 34).take 6 = ["כאן", "בתרומת", "ודאי", "כאן", "בתרומת", "דמאי"]) ∧
    (uncertain .tithe = true ∧ uncertain .primaryPriestly = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem revision (portion : Portion) :
    ((words.drop 50).take 8 = ["אף", "הוא", "ביטל", "את", "הוידוי", "וגזר", "על", "הדמאי"] ∧
     (words.drop 74).take 8 = ["כאן", "בתרומת", "מעשר", "ודאי", "כאן", "בתרומת", "מעשר", "דמאי"]) ∧
    (uncertain portion = true ↔ portion = .tithe ∨ portion = .priestlyFromTithe) := by
  refine ⟨by decide, ?_⟩
  cases portion <;> decide

end Talmud.WhatCanRemainDoubtfullyTithed
