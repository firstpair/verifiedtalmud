import VerifiedTalmud.Catalog
/-! 13a:8–9. The flags mark that Caleb rebelled against the spies’ counsel and that his wife, Bithiah daughter of Pharaoh, rebelled against her father’s idols. The name Mered (“rebel”) joins the two rebels. The flags mark a forced exile and an exile of one’s own accord. Rava reads the verse as saying Mordecai went into exile of his own accord, so he is counted among the exiles though not forced. -/
namespace Talmud.MeredWhoMarriedPharaohsDaughter
open Catalog

def paragraph8 : List String := ["ואלה", "בני", "בתיה", "אשר", "לקח", "מרד", "וכי", "מרד", "שמו", "והלא", "כלב", "שמו", "אמר", "הקב\"ה", "יבא", "כלב", "שמרד", "בעצת", "מרגלים", "וישא", "את", "בת", "פרעה", "שמרדה", "בגלולי", "בית", "אביה"]
def paragraph9 : List String := ["אשר", "הגלה", "מירושלם", "אמר", "רבא", "שגלה", "מעצמו"]

def words : List String := paragraph8 ++ paragraph9
abbrev calledMered (rebelledAgainstSpies wifeRebelledAgainstIdols : Bool) : Bool := rebelledAgainstSpies && wifeRebelledAgainstIdols
abbrev countedAsExile (forced ownAccord : Bool) : Bool := forced || ownAccord

def inPassage (p : Person) : Bool :=
  if p = «caleb» then decide ((words.drop 10).take 1 = ["כלב"]) else
  if p = «pharaohs-daughter» then decide ((words.drop 2).take 1 = ["בתיה"]) else
  if p = «pharaoh» then decide ((words.drop 22).take 1 = ["פרעה"]) else
  if p = «rava» then decide ((words.drop 31).take 1 = ["רבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «caleb» = true ∧
     inPassage «pharaohs-daughter» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["וכי", "מרד", "שמו", "והלא", "כלב", "שמו"]) ∧
    (calledMered true true = true ∧ calledMered false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (o : Bool) :
    (inPassage «caleb» = true ∧
     inPassage «pharaohs-daughter» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 4 = ["אמר", "רבא", "שגלה", "מעצמו"]) ∧
    (countedAsExile false o = o ∧ countedAsExile true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.MeredWhoMarriedPharaohsDaughter
