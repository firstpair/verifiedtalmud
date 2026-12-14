import VerifiedTalmud.Catalog
/-! 62a:3–5. The first flag marks the ḥalla or teruma itself, the second preparation in purity. The ordinary dough and olives may be prepared in purity. The brother Rabbi Yoḥanan and the other names are abbreviated or unsettled and are not linked. Count the kneader and the olive presser as one each. -/
namespace Talmud.KneaderAndOlivePresser
open Catalog

def paragraph3 : List String := ["העיד", "ר'", "יוסי", "בן", "המשולם", "משום", "ר'", "יוחנן", "אחיו", "שאמר", "משום", "ר\"א", "בן", "חסמא", "אין", "עושין", "חלת", "עם", "הארץ", "בטהרה", "אבל", "עושין", "עיסת", "חוליו", "בטהרה", "ונוטל", "הימנה", "כדי", "חלה", "ומניחה", "בכפישא", "או", "באנחותא", "וכשבא", "ע\"ה", "ליטול", "נוטל", "את", "שתיהן", "ואינו", "חושש"]
def paragraph4 : List String := ["ואין", "עושין", "תרומת", "זיתיו", "בטהרה", "אבל", "עושין", "זיתים", "חוליו", "בטהרה", "ונוטל", "הימנה", "כדי", "תרומה", "ומניחה", "בכליו", "של", "חבר", "וכשבא", "עם", "הארץ", "ליטול", "נוטל", "את", "שתיהן", "ואינו", "חושש"]
def paragraph5 : List String := ["וטעמא", "מאי", "א\"ר", "יוחנן", "משום", "כדי", "חייו", "דגבל", "ומשום", "כדי", "חייו", "דבדד"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev mayPrepare (sacredPortion inPurity : Bool) := !(sacredPortion && inPurity)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-hameshullam» then decide ((words.drop 2).take 3 = ["יוסי", "בן", "המשולם"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 14).take 11 = ["אין", "עושין", "חלת", "עם", "הארץ", "בטהרה", "אבל", "עושין", "עיסת", "חוליו", "בטהרה"]) ∧
    (mayPrepare s p = false ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (k o : Nat) :
    (inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 72).take 8 = ["משום", "כדי", "חייו", "דגבל", "ומשום", "כדי", "חייו", "דבדד"]) ∧
    (k = 1 → o = 1 → k + o = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.KneaderAndOlivePresser
