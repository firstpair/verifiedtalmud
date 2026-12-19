import VerifiedTalmud.Catalog
/-! 27b:11–12. Normalize both principal bids to issar. In the objection only the principal enters the comparison. A higher principal wins regardless of how large the owner’s separate supplement is. The treasury receives the supplement in consecrated property. For second tithe the owner benefits. Compare the same principal increment in both regimes, excluding ties. -/
namespace Talmud.TwoBidsAndTheSupplement
open Catalog

def paragraph11 : List String := ["הבעלים", "אומרים", "בעשרים", "וכל", "אדם", "בעשרים", "וכו':", "למימרא", "דחומש", "עדיף", "ורמינהו", "בעל", "הבית", "אומר", "בסלע", "ואחד", "אומר", "בסלע", "ואיסר", "של", "סלע", "ואיסר", "קודם", "מפני", "שמוסיף", "על", "הקרן"]
def paragraph12 : List String := ["הכא", "דחומשא", "רווחא", "דהקדש", "הוא", "חומש", "עדיף", "התם", "דחומשא", "רווחא", "דבעל", "הבית", "קרנא", "תיפרוק", "שפיר", "חומשא", "לא", "איכפת", "לן:"]

def words : List String := paragraph11 ++ paragraph12
def ownerScore (treasury : Bool) (principal supplement : Nat) :=
  principal + if treasury then supplement else 0

theorem textualCase (p f : Nat) :
    ((words.drop 0).take 3 = ["הבעלים", "אומרים", "בעשרים"] ∧
     (words.drop 19).take 4 = ["של", "סלע", "ואיסר", "קודם"] ∧
     (words.drop 23).take 4 = ["מפני", "שמוסיף", "על", "הקרן"]) ∧
    (ownerScore false p f < p + 1) := by
  refine ⟨by decide, ?_⟩
  simp [ownerScore]

theorem consequence (p f inc : Nat) :
    ((words.drop 28).take 4 = ["דחומשא", "רווחא", "דהקדש", "הוא"] ∧
     (words.drop 35).take 4 = ["דחומשא", "רווחא", "דבעל", "הבית"] ∧
     (words.drop 42).take 4 = ["חומשא", "לא", "איכפת", "לן:"]) ∧
    (ownerScore false p f < p + inc ∧ p + inc < ownerScore true p f ↔ 0 < inc ∧ inc < f) := by
  refine ⟨by decide, ?_⟩
  simp [ownerScore]

end Talmud.TwoBidsAndTheSupplement
