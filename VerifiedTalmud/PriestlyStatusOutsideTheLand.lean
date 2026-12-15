import VerifiedTalmud.Catalog
/-! 25a:7–8. The first flag says the place is Eretz Yisrael, Syria or anywhere the New Moon messengers reach, the second that a permanent court examines lineage there. In those places lifting of hands is proof, though sharing threshing-floor teruma is not. Because permanent courts sat there, as in Babylonia; where neither holds, lifting of hands proves nothing. Rabban Shimon ben Gamliel of this baraita is taken as the second of that name (Usha generation), the usual speaker of baraitot. -/
namespace Talmud.PriestlyStatusOutsideTheLand
open Catalog

def paragraph7 : List String := ["ת\"ש", "חזקה", "לכהונה", "נשיאות", "כפים", "וחילוק", "גרנות", "בא\"י", "ובסוריא", "ובכל", "מקום", "ששלוחי", "ראש", "חודש", "מגיעין", "נשיאות", "כפים", "ראיה", "אבל", "לא", "חילוק", "גרנות"]
def paragraph8 : List String := ["ובבל", "כסוריא", "רשב\"ג", "אומר", "אף", "אלכסנדריא", "של", "מצרים", "בראשונה", "מפני", "שבית", "דין", "קבועין", "שם"]

def words : List String := paragraph7 ++ paragraph8
abbrev liftingProvesPriesthood (inEretzYisrael fixedCourt : Bool) : Bool := inEretzYisrael || fixedCourt

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 24).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 9).take 6 = ["ובכל", "מקום", "ששלוחי", "ראש", "חודש", "מגיעין"]) ∧
    (liftingProvesPriesthood true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 31).take 5 = ["מפני", "שבית", "דין", "קבועין", "שם"]) ∧
    (liftingProvesPriesthood false true = true ∧ liftingProvesPriesthood false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.PriestlyStatusOutsideTheLand
