import VerifiedTalmud.Catalog
/-! 25a:12–14. The first flag marks the law of impurity, the second the law of immersion. When neither is set the case is sprinkling. Sprinkling is the case in dispute. Rabbi compares it to impurity and the Rabbis to immersion. -/
namespace Talmud.TongueRevealedOrConcealed
open Catalog

def paragraph12 : List String := ["אמר", "עולא", "הכל", "מודים", "בלשון", "לענין", "טומאה", "דגלוי", "הוא", "אצל", "השרץ", "מ\"ט", "(ויקרא", "טו,", "ה)", "אשר", "יגע", "בו", "אמר", "רחמנא", "והאי", "נמי", "בר", "נגיעה", "הוא"]
def paragraph13 : List String := ["לענין", "טבילה", "כטמון", "דמי", "מ\"ט", "(ויקרא", "טו,", "יג)", "ורחץ", "בשרו", "במים", "אמר", "רחמנא", "מה", "בשרו", "מאבראי", "אף", "כל", "מאבראי"]
def paragraph14 : List String := ["לא", "נחלקו", "אלא", "לענין", "הזאה", "רבי", "מדמי", "לה", "לטומאה", "ורבנן", "מדמו", "לה", "לטבילה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev treatedAsRevealed (impurity immersion likeRabbi : Bool) := impurity || (!immersion && likeRabbi)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rabi» then decide ((words.drop 49).take 2 = ["רבי", "מדמי"]) else
  false

theorem textualCase (m r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 2).take 7 = ["הכל", "מודים", "בלשון", "לענין", "טומאה", "דגלוי", "הוא"]) ∧
    (treatedAsRevealed true m r = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 49).take 8 = ["רבי", "מדמי", "לה", "לטומאה", "ורבנן", "מדמו", "לה", "לטבילה"]) ∧
    (treatedAsRevealed false false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TongueRevealedOrConcealed
