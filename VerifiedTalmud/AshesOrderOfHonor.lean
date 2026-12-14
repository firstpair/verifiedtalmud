import VerifiedTalmud.Catalog
/-! 15b:11–13. A true flag marks a matter of honor and a false flag a curse, following Rabbi’s rule. Use ordered positions for the serpent, Eve and Adam. The paragraph lists them in that sequence. -/
namespace Talmud.AshesOrderOfHonor
open Catalog

def paragraph11 : List String := ["ובשבע", "אחרונות", "מוציאין", "את", "התיבה", "לרחובה", "של", "עיר", "ונותנין", "אפר", "על", "גבי", "התיבה", "ובראש", "הנשיא", "ובראש", "אב", "בית", "דין", "וכל", "אחד", "ואחד", "נוטל", "ונותן", "בראשו", "רבי", "נתן", "אומר", "אפר", "מקלה", "הן", "מביאין", "אמר", "רב", "פפא", "כי", "תנן", "נמי", "מתניתין", "אשבע", "אחרונות", "תנן:"]
def paragraph12 : List String := ["ובראש", "הנשיא", "והדר", "תני", "כל", "אחד", "ואחד", "(נוטל", "ונותן)", "בראשו", "איני", "(והתנן)", "רבי", "אומר", "בגדולה", "מתחילין", "מן", "הגדול", "ובקללה", "מתחילין", "מן", "הקטן"]
def paragraph13 : List String := ["בגדולה", "מתחילין", "מן", "הגדול", "שנאמר", "(ויקרא", "י,", "ו)", "ויאמר", "משה", "אל", "אהרן", "ולאלעזר", "ולאיתמר", "ובקללה", "מתחילין", "מן", "הקטן", "(דאמר", "מר)", "בתחלה", "נתקלל", "נחש", "ואחר", "כך", "נתקללה", "חוה", "ואח\"כ", "נתקלל", "אדם"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev startsWithGreatest (honor : Bool) := honor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 26).take 1 = ["נתן"]) else
  if p = «rav-pappa» then decide ((words.drop 34).take 1 = ["פפא"]) else
  if p = «rabi» then decide ((words.drop 54).take 2 = ["רבי", "אומר"]) else
  if p = «moses» then decide ((words.drop 73).take 1 = ["משה"]) else
  if p = «aaron» then decide ((words.drop 75).take 1 = ["אהרן"]) else
  if p = «eve» then decide ((words.drop 90).take 1 = ["חוה"]) else
  if p = «adam» then decide ((words.drop 92).take 2 = ["נתקלל", "אדם"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     inPassage «eve» = true ∧
     inPassage «adam» = true ∧
     (words.drop 56).take 8 = ["בגדולה", "מתחילין", "מן", "הגדול", "ובקללה", "מתחילין", "מן", "הקטן"]) ∧
    (startsWithGreatest h = false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s e a : Nat) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     inPassage «eve» = true ∧
     inPassage «adam» = true ∧
     (words.drop 84).take 7 = ["בתחלה", "נתקלל", "נחש", "ואחר", "כך", "נתקללה", "חוה"]) ∧
    (s < e → e < a → s < a) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AshesOrderOfHonor
