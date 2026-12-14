import VerifiedTalmud.Catalog
/-! 52b:10–11. Rami bar Ḥama’s dilemma starts from the Mishnah’s half kav of bones; measures are counted in quarter kavs, so the threshold is two. Rava: had it been stringent, the Mishnah would have listed it. The flags mark a whole spine or skull, and an amount of only a quarter kav. -/
namespace Talmud.QuarterKavFromSpineAndSkull
open Catalog

def paragraph10 : List String := ["בעי", "רמי", "בר", "חמא", "רובע", "עצמות", "מן", "שדרה", "וגולגולת", "מאי", "כי", "קתני", "חצי", "קב", "עצמות", "היכא", "דאיכא", "משאר", "אבריו", "אבל", "מן", "שדרה", "וגולגולת", "דחמירי", "אפי'", "רובע", "עצמות", "או", "דלמא", "לא", "שנא"]
def paragraph11 : List String := ["אמר", "רבא", "ת\"ש", "השדרה", "והגולגולת", "ואי", "סלקא", "דעתך", "רובע", "עצמות", "דאתי", "מן", "שדרה", "וגולגולת", "חמיר", "ליתני", "על", "רובע", "עצמות", "הבא", "מן", "השדרה", "כו'"]

def words : List String := paragraph10 ++ paragraph11
abbrev shaves (quarterKavs : Nat) : Prop := 2 ≤ quarterKavs
abbrev shavesFor (wholeSpineOrSkull quarterOnly : Bool) := wholeSpineOrSkull || !quarterOnly

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 32).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 9 = ["כי", "קתני", "חצי", "קב", "עצמות", "היכא", "דאיכא", "משאר", "אבריו"]) ∧
    (shaves 2 ∧ (shaves n → 2 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  unfold shaves
  omega

theorem consequence (q : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 46).take 7 = ["ליתני", "על", "רובע", "עצמות", "הבא", "מן", "השדרה"]) ∧
    (shavesFor false true = false ∧ shavesFor true q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.QuarterKavFromSpineAndSkull
