import VerifiedTalmud.Catalog
/-! 31b:7–8. The first flag marks bread under a rockslide, the second bread a dog could dig out. It counts as eliminated only if a dog cannot search it out. Three handbreadths; and Rav Ḥisda says one must also nullify the bread in his heart. -/
namespace Talmud.RubbleAndTheDogsSearch
open Catalog

def paragraph7 : List String := ["מתני׳", "חמץ", "שנפלה", "עליו", "מפולת", "הרי", "הוא", "כמבוער", "רבן", "שמעון", "בן", "גמליאל", "אומר", "כל", "שאין", "הכלב", "יכול", "לחפש", "אחריו:"]
def paragraph8 : List String := ["גמ׳", "אמר", "רב", "חסדא", "וצריך", "שיבטל", "בלבו", "תנא", "כמה", "חפישת", "הכלב", "שלשה", "טפחים"]

def words : List String := paragraph7 ++ paragraph8
abbrev asEliminated (rubble dogCanReach : Bool) : Bool := rubble && !dogCanReach
abbrev eliminated (depth : Nat) (nullified : Bool) : Bool := depth ≥ 3 && nullified

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 8).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rav-chisda» then decide ((words.drop 20).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 13).take 5 = ["כל", "שאין", "הכלב", "יכול", "לחפש"]) ∧
    (asEliminated true false = true ∧ asEliminated r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 27).take 5 = ["כמה", "חפישת", "הכלב", "שלשה", "טפחים"]) ∧
    (eliminated 3 true = true ∧ eliminated 3 false = false ∧ eliminated 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RubbleAndTheDogsSearch
