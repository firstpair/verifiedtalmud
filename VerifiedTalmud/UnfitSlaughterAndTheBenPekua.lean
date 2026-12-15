import VerifiedTalmud.Catalog
/-! 106b:11–12. The first flag marks a slaughter fit to permit the meat, the second Rabbi Meir’s view, which Rabbi Yoḥanan follows. ר"מ is Rabbi Meir: an unfit slaughter is still a slaughter, so the thief pays fourfold or fivefold. The first flag marks an animal taken from its slaughtered mother’s womb. Rabbi Meir requires slaughter even for it. -/
namespace Talmud.UnfitSlaughterAndTheBenPekua
open Catalog

def paragraph11 : List String := ["ולישני", "ליה", "כגון", "שאכלו", "טריפה", "כר\"מ", "דאמר", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה"]
def paragraph12 : List String := ["ולישני", "ליה", "בבן", "פקועה", "כר\"מ", "דאמר", "בן", "פקועה", "טעון", "שחיטה"]

def words : List String := paragraph11 ++ paragraph12
abbrev paysFourOrFive (slaughterFit meirView : Bool) : Bool := slaughterFit || meirView
abbrev needsSlaughter (benPekua meirView : Bool) : Bool := !benPekua || meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 1 = ["כר\"מ"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 5 = ["שחיטה", "שאינה", "ראויה", "שמה", "שחיטה"]) ∧
    (paysFourOrFive false true = true ∧ paysFourOrFive false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 4 = ["בן", "פקועה", "טעון", "שחיטה"]) ∧
    (needsSlaughter true true = true ∧ needsSlaughter true false = false ∧ needsSlaughter false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.UnfitSlaughterAndTheBenPekua
