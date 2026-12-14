import VerifiedTalmud.Catalog
/-! 87a:12–13. The first flag marks that the Torah grants the father the profits of her youth, the second that injury counts as lowering the price at which he could sell or betroth her. Since the profits are granted, the dilemma turns on the second flag. Rabbi Elazar is the Amora Rabbi Elazar ben Pedat, Rav’s student. The father may not injure her himself, so injury may lie outside what the Torah granted him; then the compensation is hers, whatever his other rights. -/
namespace Talmud.InjuredMinorDaughter
open Catalog

def paragraph12 : List String := ["גמ׳", "בעא", "מיניה", "רבי", "אלעזר", "מרב", "החובל", "בבת", "קטנה", "של", "אחרים", "חבלה", "למי"]
def paragraph13 : List String := ["מי", "אמרינן", "כיון", "דאקני", "ליה", "רחמנא", "שבח", "נעורים", "לאב", "חבלה", "נמי", "דאבוה", "הוי", "מאי", "טעמא", "דהא", "אפחתה", "מכספה", "או", "דילמא", "שבח", "נעורים", "הוא", "דאקני", "ליה", "רחמנא", "דאי", "בעי", "לממסר", "לה", "למוכה", "שחין", "מצי", "מסר", "אבל", "חבלה", "כיון", "דאי", "בעי", "מתחבל", "בה", "לא", "מצי", "חביל", "לא", "קנייה", "ליה", "רחמנא"]

def words : List String := paragraph12 ++ paragraph13
abbrev fatherTakes (youthProfitsGranted injuryLowersPrice : Bool) : Bool := youthProfitsGranted && injuryLowersPrice

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 2 = ["רבי", "אלעזר"]) else
  if p = «rav» then decide ((words.drop 5).take 1 = ["מרב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 7 = ["החובל", "בבת", "קטנה", "של", "אחרים", "חבלה", "למי"]) ∧
    (fatherTakes true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 47).take 10 = ["אבל", "חבלה", "כיון", "דאי", "בעי", "מתחבל", "בה", "לא", "מצי", "חביל"]) ∧
    (fatherTakes g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.InjuredMinorDaughter
