import VerifiedTalmud.Catalog
/-! 31a:4–5. b is the blade length and n the neck’s width. Rabbi Zeira: the length of the neck and beyond it, so some length must remain beyond the neck. Same lengths. The question: whether “beyond” means a full second neck, so the excess would equal the neck, or only a little. -/
namespace Talmud.KnifeLongerThanTheNeck
open Catalog

def paragraph4 : List String := ["היה", "שוחט", "והתיז", "[וכו']:", "אמר", "רבי", "זירא", "מלא", "צואר", "וחוץ", "לצואר"]
def paragraph5 : List String := ["איבעיא", "להו", "מלא", "צואר", "וחוץ", "לצואר", "כמלא", "צואר", "דהוו", "לה", "תרי", "צוארי", "או", "דלמא", "מלא", "צואר", "וחוץ", "לצואר", "משהו"]

def words : List String := paragraph4 ++ paragraph5
abbrev excess (blade neck : Nat) : Nat := blade - neck

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 6).take 1 = ["זירא"]) else
  false

theorem textualCase (b n : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 4).take 7 = ["אמר", "רבי", "זירא", "מלא", "צואר", "וחוץ", "לצואר"]) ∧
    (b > n → excess b n ≥ 1) := by
  refine ⟨by decide, ?_⟩
  unfold excess
  omega

theorem consequence (b n : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 17).take 6 = ["כמלא", "צואר", "דהוו", "לה", "תרי", "צוארי"]) ∧
    (b = 2 * n → excess b n = n) := by
  refine ⟨by decide, ?_⟩
  unfold excess
  omega

end Talmud.KnifeLongerThanTheNeck
