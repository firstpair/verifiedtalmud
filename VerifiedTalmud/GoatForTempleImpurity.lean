import VerifiedTalmud.Catalog
/-! 8a:5–6. Rabbi Yehuda (the Tanna of the baraita) limits the goat to impurity of the Temple and its sacred items. The first flag marks impurity of the Temple and its sacred items, the second a transgression set apart by a sliding-scale offering; other impurities are not atoned whatever offering they bring. The Gemara explains that the Torah set apart impurity of the Temple by its sliding-scale offering, so the goat atones for it. -/
namespace Talmud.GoatForTempleImpurity
open Catalog

def paragraph5 : List String := ["אמר", "מר", "יכול", "על", "שלש", "טומאות", "הללו", "יהא", "שעיר", "מכפר", "ת\"ל", "(ויקרא", "טז,", "טז)", "מטומאות", "ולא", "כל", "טומאות", "מה", "מצינו", "שחלק", "הכתוב", "מכלל", "כל", "הטומאות", "בטומאת", "מקדש", "וקדשיו", "אף", "כאן", "בטומאת", "מקדש", "וקדשיו", "דברי", "רבי", "יהודה"]
def paragraph6 : List String := ["מאי", "חלק", "דמייתי", "בעולה", "ויורד", "אימא", "ע\"ז", "ומאי", "חלק"]

def words : List String := paragraph5 ++ paragraph6
abbrev atones (templeImpurity slidingScale : Bool) : Bool := templeImpurity && slidingScale

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 3 = ["דברי", "רבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 3 = ["בטומאת", "מקדש", "וקדשיו"]) ∧
    (atones false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 38).take 3 = ["דמייתי", "בעולה", "ויורד"]) ∧
    (atones true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoatForTempleImpurity
