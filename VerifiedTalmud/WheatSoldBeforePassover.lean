import VerifiedTalmud.Catalog
/-! 40b:2–5. Compare the first ruling with the revised one for sales in small measures. The flags record a gentile buyer and sale in small measures, so that the grain is used up before Passover. -/
namespace Talmud.WheatSoldBeforePassover
open Catalog

def paragraph2 : List String := ["ההוא", "ארבא", "דחיטי", "דטבעא", "בחישתא", "שריא", "רבא", "לזבוני", "לנכרים"]
def paragraph3 : List String := ["איתיביה", "רבה", "בר", "ליואי", "לרבא", "בגד", "שאבד", "בו", "כלאים", "הרי", "זה", "לא", "ימכרנו", "לנכרי", "ולא", "יעשה", "בו", "מרדעת", "לחמור", "אבל", "עושין", "אותו", "תכריכין", "למת"]
def paragraph4 : List String := ["לנכרי", "מאי", "טעמא", "לא", "לאו", "משום", "דהדר", "מזבין", "לישראל"]
def paragraph5 : List String := ["הדר", "אמר", "רבא", "לזבינהו", "קבא", "קבא", "לישראל", "כי", "היכי", "דכליא", "קמי", "פיסחא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev firstRuling (toGentile : Bool) := toGentile
abbrev maySell (toGentile small : Bool) := !toGentile && small

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 2 = ["שריא", "רבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["שריא", "רבא", "לזבוני", "לנכרים"] ∧
     (words.drop 45).take 4 = ["לזבינהו", "קבא", "קבא", "לישראל"]) ∧
    (maySell g true ≠ firstRuling g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 49).take 5 = ["כי", "היכי", "דכליא", "קמי", "פיסחא"]) ∧
    (maySell g s = true ↔ g = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

end Talmud.WheatSoldBeforePassover
