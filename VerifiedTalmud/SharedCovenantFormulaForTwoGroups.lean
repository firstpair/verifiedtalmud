import VerifiedTalmud.Catalog
/-! 137b:8–9. Compare the third word of the formula introducing the person reciting the first blessing. Compare the words preceding the three-word closing blessing. Jeremiah is cited explicitly in the first version. -/
namespace Talmud.SharedCovenantFormulaForTwoGroups
open Catalog

def paragraph8 : List String := ["המל", "את", "הגרים", "אומר", "ברוך", "אתה", "ה'", "אלהינו", "מלך", "העולם", "אקב\"ו", "על", "המילה", "והמברך", "אומר", "אקב\"ו", "למול", "את", "הגרים", "ולהטיף", "מהם", "דם", "ברית", "שאילמלא", "דם", "ברית", "לא", "נתקיימו", "שמים", "וארץ", "שנאמר", "(ירמיהו", "לג,", "כה)", "אם", "לא", "בריתי", "יומם", "ולילה", "חוקות", "שמים", "וארץ", "לא", "שמתי", "בא\"י", "כורת", "הברית"]
def paragraph9 : List String := ["המל", "את", "העבדים", "אומר", "אקב\"ו", "על", "המילה", "והמברך", "אומר", "אקב\"ו", "למול", "את", "העבדים", "ולהטיף", "מהם", "דם", "ברית", "שאילמלא", "דם", "ברית", "חוקות", "שמים", "וארץ", "לא", "נתקיימו", "שנאמ'", "אם", "לא", "בריתי", "יומם", "ולילה", "חוקות", "שמים", "וארץ", "לא", "שמתי", "בא\"י", "כורת", "הברית:"]

def words : List String := paragraph8 ++ paragraph9
abbrev citation := «jeremiah»
abbrev shared (line : List String) := line.reverse.drop 3 |>.take 10
abbrev target (line : List String) := line[2]?

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 31).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase  :
    (inPassage «jeremiah» = true ∧
     (words.drop 0).take 3 = ["המל", "את", "הגרים"] ∧
     (words.drop 47).take 3 = ["המל", "את", "העבדים"]) ∧
    (target paragraph8 = some "הגרים" ∧ target paragraph9 = some "העבדים") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jeremiah» = true ∧
     (words.drop 34).take 10 = ["אם", "לא", "בריתי", "יומם", "ולילה", "חוקות", "שמים", "וארץ", "לא", "שמתי"] ∧
     (words.drop 73).take 10 = ["אם", "לא", "בריתי", "יומם", "ולילה", "חוקות", "שמים", "וארץ", "לא", "שמתי"]) ∧
    (citation = «jeremiah» ∧ shared paragraph8 = shared paragraph9 ∧ (shared paragraph9).length = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SharedCovenantFormulaForTwoGroups
