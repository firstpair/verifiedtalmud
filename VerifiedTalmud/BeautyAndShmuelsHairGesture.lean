import VerifiedTalmud.Catalog
/-! 2b:8–9. True codes naziriteship and false beautification of commandments. The words alone leave both readings in play. Shmuel treats holding the hair as the contextual cue selecting naziriteship in this exchange. -/
namespace Talmud.BeautyAndShmuelsHairGesture
open Catalog

def paragraph8 : List String := ["אהא", "נאה", "נזיר:", "ודלמא", "אנאה", "לפניו", "במצות", "כדתניא", "(שמות", "טו,", "ב)", "זה", "אלי", "ואנוהו", "אנאה", "לפניו", "במצות", "אעשה", "לפניו", "סוכה", "נאה", "לולב", "נאה", "ציצית", "נאה", "אכתוב", "לפניו", "ספר", "תורה", "נאה", "ואכרכנו", "בשיראין", "נאים"]
def paragraph9 : List String := ["אמר", "שמואל", "שתפוס", "בשערו", "ואמר", "אנאה"]

def words : List String := paragraph8 ++ paragraph9
abbrev readings132 (hair : Bool) := [true, false].filter (fun naz => naz || !hair)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["אהא", "נאה", "נזיר:"] ∧
     (words.drop 3).take 4 = ["ודלמא", "אנאה", "לפניו", "במצות"]) ∧
    (readings132 false = [true,false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 6 = ["אמר", "שמואל", "שתפוס", "בשערו", "ואמר", "אנאה"]) ∧
    ((readings132 true).contains n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BeautyAndShmuelsHairGesture
