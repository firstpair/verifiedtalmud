import VerifiedTalmud.Catalog
/-! 46a:13–14. Method 0 is waiting until it is baked, 1 cooling the dough in cold water, 2 another way. The first flag says the view is Rabbi Eliezer’s, the second that cold water is used. Rabbi Eliezer: she does not name it until it is baked. ר״א is read as Rabbi Eliezer, as in the Mishnah (Pesachim 3:3) and the English. He says she puts it in cold water, so it does not become leaven. Ben Beteira is left unnamed because the catalog has two entries for him. -/
namespace Talmud.ChallaSeparatedInImpurityOnTheFestival
open Catalog

def paragraph13 : List String := ["מתני׳", "כיצד", "מפרישין", "חלה", "בטומאה", "ביו\"ט"]
def paragraph14 : List String := ["ר\"א", "אומר", "לא", "תקרא", "לה", "שם", "עד", "שתאפה", "בן", "בתירא", "אומר", "תטיל", "בצונן", "א\"ר", "יהושע"]

def words : List String := paragraph13 ++ paragraph14
abbrev method (eliezer coldWater : Bool) : Nat := if eliezer then 0 else if coldWater then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 2 = ["ר\"א", "אומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 6 = ["לא", "תקרא", "לה", "שם", "עד", "שתאפה"]) ∧
    (method true c = 0) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 3 = ["אומר", "תטיל", "בצונן"]) ∧
    (method false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChallaSeparatedInImpurityOnTheFestival
