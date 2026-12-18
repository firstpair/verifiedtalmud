import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 9b:10–12. The flags mark water from the ocean, water from above, and the view of Rabbi Eliezer. Rabbi Eliezer says the ocean and Rabbi Yehoshua the upper waters. The first flag marks clouds perforated like a sieve and the second drops touching one another. The clouds are pierced like a sieve, so no drop touches another and the soil is not ruined. -/
namespace Talmud.WhenceTheWorldDrinks
open Catalog

def paragraph10 : List String := ["תניא", "ר'", "אליעזר", "אומר", "כל", "העולם", "כולו", "ממימי", "אוקיינוס", "הוא", "שותה", "שנאמר", "(בראשית", "ב,", "ו)", "ואד", "יעלה", "מן", "הארץ", "והשקה", "את", "כל", "פני", "האדמה", "אמר", "לו", "רבי", "יהושע", "והלא", "מימי", "אוקיינוס", "מלוחין", "הן", "אמר", "לו", "ממתקין", "בעבים"]
def paragraph11 : List String := ["ר'", "יהושע", "אומר", "כל", "העולם", "כולו", "ממים", "העליונים", "הוא", "שותה", "שנאמר", "(דברים", "יא,", "יא)", "למטר", "השמים", "תשתה", "מים", "אלא", "מה", "אני", "מקיים", "ואד", "יעלה", "מן", "הארץ", "מלמד", "שהעננים", "מתגברים", "ועולים", "לרקיע", "ופותחין", "פיהן", "כנוד", "ומקבלין", "מי", "מטר", "שנאמר", "(איוב", "לו,", "כז)", "יזקו", "מטר", "לאדו"]
def paragraph12 : List String := ["ומנוקבות", "הן", "ככברה", "ובאות", "ומחשרות", "מים", "על", "גבי", "קרקע", "שנאמר", "(שמואל", "ב", "כב,", "יב)", "חשרת", "מים", "עבי", "שחקים", "ואין", "בין", "טיפה", "לטיפה", "אלא", "כמלא", "נימא", "ללמדך", "שגדול", "יום", "הגשמים", "כיום", "שנבראו", "בו", "שמים", "וארץ"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev wateredFrom (fromOcean fromAbove eliezerView : Bool) := if eliezerView then fromOcean else fromAbove
abbrev soilDamaged (sieveClouds dropsTouch : Bool) := !sieveClouds && dropsTouch

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 4 = ["אליעזר", "אומר", "כל", "העולם"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 38).take 4 = ["יהושע", "אומר", "כל", "העולם"]) else
  false


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((paragraph11.drop 38).take 3 = ["(איוב", "לו,", "כז)"]) else
  false

theorem textualCase (o a : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 7 = ["כל", "העולם", "כולו", "ממימי", "אוקיינוס", "הוא", "שותה"]) ∧
    (wateredFrom o a true = o ∧ wateredFrom o a false = a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem consequence (d : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 81).take 3 = ["ומנוקבות", "הן", "ככברה"]) ∧
    (soilDamaged true d = false ∧ soilDamaged false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhenceTheWorldDrinks
