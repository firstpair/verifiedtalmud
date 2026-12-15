import VerifiedTalmud.Catalog
/-! 52a:11–12. “When he has finished atoning”: the atonements are complete, so on Rabbi Yishmael’s reading the pouring is not essential. The first flag marks an omitted pouring, the second an essential rite. If an offering whose blood is not brought inside needs the base, then one whose blood is brought inside surely needs it. -/
namespace Talmud.RemainderAtTheBaseDoesNotBlock
open Catalog

def paragraph11 : List String := ["יכול", "יעכבנו", "ת\"ל", "(ויקרא", "טז,", "כ)", "וכלה", "מכפר", "את", "הקדש", "שלמו", "כל", "הכפרות", "כולן", "דברי", "רבי", "ישמעאל"]
def paragraph12 : List String := ["קל", "וחומר", "לפר", "כהן", "משיח", "(משעיר", "נשיא)", "מעתה", "ומה", "מי", "שאין", "נכנס", "דמו", "לפנים", "לא", "חובה", "ולא", "מצוה", "טעון", "יסוד", "מי", "שנכנס", "דמו", "לפנים", "בין", "לחובה", "בין", "למצוה", "אינו", "דין", "שטעון", "יסוד"]

def words : List String := paragraph11 ++ paragraph12
abbrev blocksAtonement (omittedBase essential : Bool) : Bool := omittedBase && essential
abbrev requiresBase (bloodInside outerRequires : Bool) : Bool := outerRequires || bloodInside
abbrev teacher : Person := «rabbi-yishmael-b-elisha»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 14).take 3 = ["דברי", "רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 7 = ["שלמו", "כל", "הכפרות", "כולן", "דברי", "רבי", "ישמעאל"]) ∧
    (teacher = «rabbi-yishmael-b-elisha» ∧ blocksAtonement true false = false ∧ blocksAtonement true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 37).take 8 = ["מי", "שנכנס", "דמו", "לפנים", "בין", "לחובה", "בין", "למצוה"]) ∧
    (requiresBase true true = true ∧ requiresBase false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemainderAtTheBaseDoesNotBlock
