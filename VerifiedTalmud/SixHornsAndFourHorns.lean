import VerifiedTalmud.Catalog
/-! 37b:9–11. The word horns occurs three times, read as plurals they give six; four are the commandment and the rest are indispensable. Two of the words are read without the plural spelling, giving four; three are the commandment and one is indispensable. -/
namespace Talmud.SixHornsAndFourHorns
open Catalog

def paragraph9 : List String := ["והחטאת", "שתי", "מתנות:", "אמר", "רב", "הונא", "מ\"ט", "דב\"ש"]
def paragraph10 : List String := ["(ויקרא", "ד,", "ז)", "קרנות", "קרנות", "קרנות", "הרי", "כאן", "שש", "ארבעה", "למצוה", "ושתים", "לעכב"]
def paragraph11 : List String := ["ובית", "הלל", "קרנת", "קרנת", "קרנות", "הרי", "כאן", "ארבע", "שלש", "למצוה", "ואחת", "לעכב"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev shammaiPlacements : Nat := 6
abbrev hillelPlacements : Nat := 4

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 14).take 7 = ["הרי", "כאן", "שש", "ארבעה", "למצוה", "ושתים", "לעכב"]) ∧
    (n = shammaiPlacements - 4 → n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold shammaiPlacements
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 26).take 7 = ["הרי", "כאן", "ארבע", "שלש", "למצוה", "ואחת", "לעכב"]) ∧
    (n = hillelPlacements - 3 → n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold hillelPlacements
  omega

end Talmud.SixHornsAndFourHorns
