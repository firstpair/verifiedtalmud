import VerifiedTalmud.Catalog
/-! 14b:13–14. The flags mark a priest, conveying on foot, and the view that passing by hand counts as conveying. A non-priest’s conveying is invalid on every view, even Rabbi Shimon’s. Rabbi Elazar, Ulla’s teacher, is taken to be Rabbi Elazar ben Pedat. The dilemma is whether passing the blood from hand to hand counts; the two values of the last flag give the two sides for a priest who does not walk. -/
namespace Talmud.ConveyingByANonPriestEvenForRabbiShimon
open Catalog

def paragraph13 : List String := ["איתמר", "[נמי]", "אמר", "עולא", "א\"ר", "אלעזר", "הולכה", "בזר", "פסולה", "אפילו", "לרבי", "שמעון"]
def paragraph14 : List String := ["איבעיא", "להו", "הולכה", "שלא", "ברגל", "שמה", "הולכה", "או", "לא", "שמה", "הולכה"]

def words : List String := paragraph13 ++ paragraph14
abbrev conveyingValid (byPriest byFoot handPassingCounts : Bool) := byPriest && (byFoot || handPassingCounts)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 2).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 2 = ["לרבי", "שמעון"]) else
  false

theorem textualCase (f h : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 6 = ["הולכה", "בזר", "פסולה", "אפילו", "לרבי", "שמעון"]) ∧
    (conveyingValid false f h = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 9 = ["הולכה", "שלא", "ברגל", "שמה", "הולכה", "או", "לא", "שמה", "הולכה"]) ∧
    (conveyingValid true false true = true ∧ conveyingValid true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConveyingByANonPriestEvenForRabbiShimon
