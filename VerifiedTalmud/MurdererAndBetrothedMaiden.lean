import VerifiedTalmud.Catalog
/-! 74a:17–19. The victim of either pursuit may be saved at the cost of the pursuer’s life. In both cases one must die rather than transgress. -/
namespace Talmud.MurdererAndBetrothedMaiden
open Catalog

def paragraph17 : List String := ["גילוי", "עריות", "ושפיכות", "דמים", "כדרבי", "דתניא", "רבי", "אומר", "(דברים", "כב,", "כו)", "כי", "כאשר", "יקום", "איש", "על", "רעהו", "ורצחו", "נפש", "כן", "הדבר", "הזה", "וכי", "מה", "למדנו", "מרוצח"]
def paragraph18 : List String := ["מעתה", "הרי", "זה", "בא", "ללמד", "ונמצא", "למד", "מקיש", "רוצח", "לנערה", "המאורסה", "מה", "נערה", "המאורסה", "ניתן", "להצילו", "בנפשו", "אף", "רוצח", "ניתן", "להצילו", "בנפשו"]
def paragraph19 : List String := ["ומקיש", "נערה", "המאורסה", "לרוצח", "מה", "רוצח", "יהרג", "ואל", "יעבור", "אף", "נערה", "המאורסה", "תהרג", "ואל", "תעבור"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev savedAtPursuersCost (pursuesToKill pursuesBetrothed : Bool) := pursuesToKill || pursuesBetrothed
abbrev dieRatherThanTransgress (murder forbiddenRelation : Bool) := murder || forbiddenRelation

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 6).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (k b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 37).take 11 = ["מה", "נערה", "המאורסה", "ניתן", "להצילו", "בנפשו", "אף", "רוצח", "ניתן", "להצילו", "בנפשו"]) ∧
    (savedAtPursuersCost k true = true ∧ savedAtPursuersCost true b = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases b <;> decide

theorem consequence (f m : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 52).take 11 = ["מה", "רוצח", "יהרג", "ואל", "יעבור", "אף", "נערה", "המאורסה", "תהרג", "ואל", "תעבור"]) ∧
    (dieRatherThanTransgress true f = true ∧ dieRatherThanTransgress m true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.MurdererAndBetrothedMaiden
