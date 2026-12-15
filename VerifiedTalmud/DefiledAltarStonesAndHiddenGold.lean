import VerifiedTalmud.Catalog
/-! 52b:10–11. The first flag says they are broken, the second that they are cut with iron; the Torah requires whole stones untouched by iron. The flag says Jerusalem’s gold and silver were most of the world’s. Rav Oshaya reports the wish because of Jerusalem’s silver and gold; רב אושעיא is the catalog’s rav-hoshaya. -/
namespace Talmud.DefiledAltarStonesAndHiddenGold
open Catalog

def paragraph10 : List String := ["אמרי", "היכי", "נעביד", "ניתברינהו", "(דברים", "כז,", "ו)", "אבנים", "שלמות", "אמר", "רחמנא", "ננסרינהו", "(דברים", "כז,", "ה)", "לא", "תניף", "עליהם", "ברזל", "אמר", "רחמנא"]
def paragraph11 : List String := ["ואמאי", "ליתברינהו", "ולישקלינהו", "לנפשייהו", "מי", "לא", "אמר", "רב", "אושעיא", "בקשו", "לגנוז", "כל", "כסף", "וזהב", "שבעולם", "משום", "כספא", "ודהבא", "של", "ירושלים", "והוינן", "בה", "ירושלים", "הויא", "רובא", "דעלמא"]

def words : List String := paragraph10 ++ paragraph11
abbrev usable (broken cut : Bool) : Bool := !broken && !cut
abbrev soughtToHide (p : Person) (jerusalemMajority : Bool) : Bool := decide (p = «rav-hoshaya») && jerusalemMajority

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 28).take 2 = ["רב", "אושעיא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 7).take 4 = ["אבנים", "שלמות", "אמר", "רחמנא"]) ∧
    (usable a b = true ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 30).take 6 = ["בקשו", "לגנוז", "כל", "כסף", "וזהב", "שבעולם"]) ∧
    (soughtToHide «rav-hoshaya» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DefiledAltarStonesAndHiddenGold
