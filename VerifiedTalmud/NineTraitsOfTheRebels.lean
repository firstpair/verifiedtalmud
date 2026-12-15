import VerifiedTalmud.Catalog
/-! 20b:7–8. Rabbi says one should not drink from one cup with his eyes on another; Ravina says it applies even between his own two wives. The flags mark thinking of another woman and her being his wife. The rebels are children of nine traits, recalled by the letters אסנ"ת משגע"ח: four letters and five letters, nine in all. -/
namespace Talmud.NineTraitsOfTheRebels
open Catalog

def paragraph7 : List String := ["ולא", "תתורו", "אחרי", "לבבכם", "מכאן", "אמר", "רבי", "אל", "ישתה", "אדם", "בכוס", "זה", "ויתן", "עיניו", "בכוס", "אחר", "אמר", "רבינא", "לא", "נצרכא", "אלא", "דאפילו", "שתי", "נשיו"]
def paragraph8 : List String := ["וברותי", "מכם", "המורדים", "והפושעים", "בי", "אמר", "רבי", "לוי", "אלו", "בני", "תשע", "מדות", "בני", "אסנ\"ת", "משגע\"ח"]

def words : List String := paragraph7 ++ paragraph8
abbrev forbiddenThought (thinksOfAnother anotherIsHisWife : Bool) : Bool := thinksOfAnother
abbrev mnemonicLetters (first second : Nat) : Nat := first + second

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 6).take 3 = ["רבי", "אל", "ישתה"]) else
  if p = «ravina-(i)» then decide ((words.drop 16).take 2 = ["אמר", "רבינא"]) else
  if p = «rabbi-levi» then decide ((words.drop 30).take 2 = ["רבי", "לוי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 21).take 3 = ["דאפילו", "שתי", "נשיו"]) ∧
    (forbiddenThought true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 33).take 3 = ["בני", "תשע", "מדות"]) ∧
    (a = 4 → b = 5 → mnemonicLetters a b = 9) := by
  refine ⟨by decide, ?_⟩
  unfold mnemonicLetters
  omega

end Talmud.NineTraitsOfTheRebels
