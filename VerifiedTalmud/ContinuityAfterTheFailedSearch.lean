import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.PublicityAndPriestlyLineage
/-! 69b:10, 69b:11, 69b:15, 69b:16. In Rabbi Yosei’s case the sons of Habaiah, Hakkoz and Barzillai retain the prior provincial practice despite the register search. Distinguish the priestly house from its namesake Barzillai the Gileadite and keep the title Tirshatha as transmitted. Reuse the inference from the parallel in Ketubot. Even accepting elevation from teruma, a failed search changes inferred lineage precisely for an otherwise qualifying practice. Under a narrow reading of the Tirshatha’s restriction, everything outside the highest category would be available, including the Torah-level teruma excluded by that answer. Distinguish item classes by predicates. Model the two excluded designations as Torah teruma and portions raised from offerings. The second answer continues to allow the rabbinic practice, here outside both designations. -/
namespace Talmud.ContinuityAfterTheFailedSearch
open Catalog

def paragraph10 : List String := ["ואמר", "להם", "הרי", "אתם", "בחזקתכם", "במה", "הייתם", "אוכלים", "בגולה", "בקדשי", "הגבול", "אף", "כאן", "נמי", "בקדשי", "הגבול"]
def paragraph11 : List String := ["ולמאן", "דאמר", "מעלים", "מתרומה", "ליוחסין", "הני", "דאכול", "בתרומה", "אתו", "לאסוקינהו", "שאני", "התם", "דריע", "חזקתייהו"]
def paragraph15 : List String := ["והכתיב", "(עזרא", "ב,", "סג)", "ויאמר", "התרשתא", "להם", "אשר", "לא", "יאכלו", "מקדש", "הקדשים", "בקדש", "הקדשים", "הוא", "דלא", "יאכל", "הא", "כל", "מידי", "ניכול"]
def paragraph16 : List String := ["הכי", "קאמר", "לא", "מידי", "דמיקרי", "קדש", "ולא", "מידי", "דמיקרי", "קדשים", "לא", "מידי", "דמיקרי", "קדש", "דכתיב", "(ויקרא", "כב,", "י)", "וכל", "זר", "לא", "יאכל", "קדש", "ולא", "מידי", "דמיקרי", "קדשים", "דאמר", "קרא", "(ויקרא", "כב,", "יב)", "ובת", "כהן", "כי", "תהיה", "לאיש", "זר", "היא", "בתרומת", "הקדשים", "לא", "תאכל", "ואמר", "מר", "במורם", "מן", "הקדשים"]
def context69bp9 : List String := ["חללי", "גירי", "וחרורי", "חללי", "מנלן", "דתניא", "ר'", "יוסי", "אומר", "גדולה", "חזקה", "שנא'", "(עזרא", "ב,", "סא)", "ומבני", "הכהנים", "בני", "חביה", "בני", "הקוץ", "בני", "ברזילי", "אשר", "לקח", "מבנות", "ברזילי", "הגלעדי", "אשה", "ויקרא", "על", "שמם", "אלה", "בקשו", "כתבם", "המתייחשים", "ולא", "נמצאו", "ויגואלו", "מן", "הכהונה", "ויאמר", "התרשתא", "להם", "אשר", "לא", "יאכלו", "מקדש", "הקדשים", "עד", "עמוד", "כהן", "לאורים", "ותומים"]
def context69bp13 : List String := ["ואיבעית", "אימא", "לעולם", "השתא", "נמי", "בדרבנן", "אכול", "בדאורייתא", "לא", "אכול", "וכי", "מסקינן", "מתרומה", "ליוחסין", "מדאורייתא", "מדרבנן", "לא", "מסקינן"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph15 ++ paragraph16

def standing (prior failed : Bool) :=
  (prior, PublicityAndPriestlyLineage.inferLineage true failed prior)
def narrow (highest : Bool) := !highest
def expanded (highest holy portions : Bool) := !highest && !holy && !portions

def inPassage (p : Person) : Bool :=
  if p = «habaiah-priestly-family» then decide ((context69bp9.drop 17).take 2 = ["בני", "חביה"]) else
  if p = «hakkoz-priestly-family» then decide ((context69bp9.drop 19).take 2 = ["בני", "הקוץ"]) else
  if p = «barzillai-priestly-family» then decide ((context69bp9.drop 21).take 2 = ["בני", "ברזילי"]) else
  if p = «barzilai-the-giladi» then decide ((context69bp9.drop 25).take 3 = ["מבנות", "ברזילי", "הגלעדי"]) else
  if p = «tirshatha-ezra» then decide ((words.drop 34).take 2 = ["ויאמר", "התרשתא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context69bp9.drop 7).take 4 = ["יוסי", "אומר", "גדולה", "חזקה"]) else
  false

theorem existingRights (p : Bool) :
    (inPassage «habaiah-priestly-family» = true ∧
     inPassage «hakkoz-priestly-family» = true ∧
     inPassage «barzillai-priestly-family» = true ∧
     inPassage «barzilai-the-giladi» = true ∧
     inPassage «tirshatha-ezra» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (context69bp9.drop 32).take 6 = ["אלה", "בקשו", "כתבם", "המתייחשים", "ולא", "נמצאו"] ∧
     (words.drop 2).take 3 = ["הרי", "אתם", "בחזקתכם"] ∧
     (words.drop 9).take 7 = ["בקדשי", "הגבול", "אף", "כאן", "נמי", "בקדשי", "הגבול"]) ∧
    (standing p true = (p, false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem sameException (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (context69bp9.drop 32).take 6 = ["אלה", "בקשו", "כתבם", "המתייחשים", "ולא", "נמצאו"] ∧
     (words.drop 16).take 5 = ["ולמאן", "דאמר", "מעלים", "מתרומה", "ליוחסין"] ∧
     (words.drop 26).take 4 = ["שאני", "התם", "דריע", "חזקתייהו"]) ∧
    ((standing p true).2 ≠ (standing p false).2 ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem literalScope (h : Bool) :
    (inPassage «tirshatha-ezra» = true ∧
     (context69bp13.drop 5).take 5 = ["בדרבנן", "אכול", "בדאורייתא", "לא", "אכול"] ∧
     (words.drop 37).take 5 = ["אשר", "לא", "יאכלו", "מקדש", "הקדשים"] ∧
     (words.drop 47).take 4 = ["הא", "כל", "מידי", "ניכול"]) ∧
    (narrow h = true ∧ expanded h true false = false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem separateWords (h t p : Bool) :
    (inPassage «tirshatha-ezra» = true ∧
     (context69bp13.drop 5).take 5 = ["בדרבנן", "אכול", "בדאורייתא", "לא", "אכול"] ∧
     (words.drop 53).take 8 = ["לא", "מידי", "דמיקרי", "קדש", "ולא", "מידי", "דמיקרי", "קדשים"] ∧
     (words.drop 69).take 5 = ["וכל", "זר", "לא", "יאכל", "קדש"] ∧
     (words.drop 96).take 3 = ["במורם", "מן", "הקדשים"]) ∧
    (narrow h ≠ expanded h t p ↔ h = false ∧ (t = true ∨ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> cases p <;> decide

end Talmud.ContinuityAfterTheFailedSearch
