import VerifiedTalmud.Catalog
/-! 20a:4. Compare entry followed by removal before eating. The explanation tested against Rabbi Yosei’s position treats the outstanding gifts as separated for the eating restriction. The objection invokes Rabbi Shimon ben Yehuda’s report in Rabbi Yosei’s name. Rabba distinguishes the Torah condition on eating from rabbinic retention by the walls, which requires actual separation here. -/
namespace Talmud.UnseparatedTitheAtTheWall
open Catalog

def words : List String := ["אי", "הכי", "מאי", "למימרא", "הכא", "במאי", "עסקינן", "כגון", "דעיילינהו", "בטיבלייהו", "וקסבר", "מתנות", "שלא", "הורמו", "כמי", "שהורמו", "דמיין"]

def context20ap5 : List String := ["וסבר", "ר'", "יוסי", "מתנות", "שלא", "הורמו", "כמי", "שהורמו", "דמי", "והתניא", "רבי", "שמעון", "בן", "יהודה", "אומר", "משום", "רבי", "יוסי", "לא", "נחלקו", "בית", "שמאי", "ובית", "הלל", "על", "פירות", "שלא", "נגמרה", "מלאכתן", "ועברו", "בירושלים", "שיפדה", "מעשר", "שני", "שלהן", "ויאכל", "בכל", "מקום"]
def context20ap7 : List String := ["אמר", "רבה", "מחיצה", "לאכול", "דאורייתא", "מחיצה", "לקלוט", "דרבנן", "וכי", "גזור", "רבנן", "כי", "איתיה", "בעיניה", "בטבליה", "לא", "גזור", "רבנן"]
def context20ap3 : List String := ["טעמא", "דאיתיה", "בירושלים", "הא", "בגבולין", "לוקה", "שלש", "דאע\"ג", "דלאו", "רואה", "פני", "חומה", "דעיילי", "ואפקי"]
def context20ap6 : List String := ["ועל", "מה", "נחלקו", "על", "פירות", "שנגמרה", "מלאכתן", "ועברו", "בירושלים", "שבית", "שמאי", "אומרים", "יחזיר", "מעשר", "שני", "שלהם", "ויאכל", "בירושלים", "וב\"ה", "אומרים", "יפדה", "ויאכל", "בכל", "מקום", "ואי", "סלקא", "דעתך", "מתנות", "שלא", "הורמו", "כמי", "שהורמו", "דמיין", "הא", "קלטוהו", "מחיצות"]
def eating (entered separate treated : Bool) := entered && (separate || treated)
def retention (entered separate : Bool) := entered && separate
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context20ap5.drop 1).take 2 = ["ר'", "יוסי"]) else
  if p = «rabbi-shimon-b-yehudah» then decide ((context20ap5.drop 10).take 4 = ["רבי", "שמעון", "בן", "יהודה"]) else
  if p = «rabbah-b-nachmani» then decide ((context20ap7.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (entry real : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 3 = ["כגון", "דעיילינהו", "בטיבלייהו"] ∧
     (words.drop 11).take 6 = ["מתנות", "שלא", "הורמו", "כמי", "שהורמו", "דמיין"]) ∧
    (((context20ap3.drop 12).take 2 = ["דעיילי", "ואפקי"]) ∧ (eating entry real true ≠ eating entry real false ↔ entry = true ∧ real = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases entry <;> cases real <;> decide

theorem consequence (entry real treated : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 11).take 6 = ["מתנות", "שלא", "הורמו", "כמי", "שהורמו", "דמיין"]) ∧
    (((context20ap6.drop 33).take 3 = ["הא", "קלטוהו", "מחיצות"] ∧ (context20ap7.drop 2).take 6 = ["מחיצה", "לאכול", "דאורייתא", "מחיצה", "לקלוט", "דרבנן"] ∧ (context20ap7.drop 14).take 4 = ["בטבליה", "לא", "גזור", "רבנן"]) ∧ (eating entry real treated ≠ retention entry real ↔ entry = true ∧ real = false ∧ treated = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases entry <;> cases real <;> cases treated <;> decide

end Talmud.UnseparatedTitheAtTheWall
