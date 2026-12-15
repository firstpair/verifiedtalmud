import VerifiedTalmud.Catalog
/-! 26b:2–3. A minor is excluded, but not a shaḥuf, of whom Shmuel says the warning takes effect and he disqualifies her from teruma. The flags mark a minor and an impotent man. One might think “lay with her carnally” excludes a man who cannot emit seed; Shmuel teaches that it does not. The flags mark seed and manhood. -/
namespace Talmud.WarningAboutTheShachuf
open Catalog

def paragraph2 : List String := ["חוץ", "מן", "הקטן", "[וכו']", "איש", "אמר", "רחמנא", "ולא", "קטן", "ושאינו", "איש", "למעוטי", "מאי", "אילימא", "למעוטי", "שחוף", "והאמר", "שמואל", "שחוף", "מקנין", "על", "ידו", "ופוסל", "בתרומה"]
def paragraph3 : List String := ["מקנין", "על", "ידו", "פשיטא", "מהו", "דתימא", "(במדבר", "ה,", "יג)", "ושכב", "איש", "אותה", "שכבת", "זרע", "אמר", "רחמנא", "והא", "לאו", "בר", "הכי", "הוא", "קמ\"ל"]

def words : List String := paragraph2 ++ paragraph3
abbrev excluded (minor impotent : Bool) : Bool := minor
abbrev warningTakes (hasSeed isMan : Bool) : Bool := isMan

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 2 = ["והאמר", "שמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 5 = ["איש", "אמר", "רחמנא", "ולא", "קטן"]) ∧
    (excluded true s = true ∧ excluded false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 40).take 5 = ["והא", "לאו", "בר", "הכי", "הוא"]) ∧
    (warningTakes s true = true ∧ warningTakes s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WarningAboutTheShachuf
