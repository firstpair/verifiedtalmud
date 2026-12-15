import VerifiedTalmud.Catalog
/-! 39b:19–21. The latter clause is read literally: the admission concerns a different item from the claim, so he is exempt from the oath. The first flag is a claim for gold; the second an admission of silver. Rav: the whole mishna speaks of claims in value, but a litra of gold is different, since a litra is a weight and not a coin. The first flag is a claim for a litra of gold; the second that the claim is stated in coins. -/
namespace Talmud.LitraOfGoldIsDifferent
open Catalog

def paragraph19 : List String := ["ה\"נ", "מסתברא", "מדקתני", "סיפא", "ליטרא", "זהב", "יש", "לי", "בידך", "אין", "לך", "בידי", "אלא", "ליטרא", "כסף", "פטור", "אי", "אמרת", "בשלמא", "דוקא", "קתני", "משום", "הכי", "פטור", "אלא", "אי", "אמרת", "שוה", "אמאי", "פטור", "ליטרא", "טובא", "הוי"]
def paragraph20 : List String := ["אלא", "מדסיפא", "דוקא", "רישא", "נמי", "דוקא"]
def paragraph21 : List String := ["לימא", "תיהוי", "תיובתא", "דרב", "אמר", "לך", "רב", "כולה", "מתני'", "שוה", "וליטרא", "זהב", "שאני"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev exemptDifferentKind (claimGold admitSilver : Bool) : Bool := claimGold && admitSilver
abbrev readAsValue (litraGold isCoin : Bool) : Bool := isCoin && !litraGold

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 42).take 1 = ["דרב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 4).take 5 = ["ליטרא", "זהב", "יש", "לי", "בידך"]) ∧
    (exemptDifferentKind true true = true ∧ exemptDifferentKind false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 49).take 3 = ["וליטרא", "זהב", "שאני"]) ∧
    (readAsValue true c = false ∧ readAsValue false true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LitraOfGoldIsDifferent
