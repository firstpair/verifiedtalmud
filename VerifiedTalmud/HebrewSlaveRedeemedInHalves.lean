import VerifiedTalmud.Catalog
/-! 20b:7–9. The first flag says his redemption is learned from the ancestral field, which is not redeemed in halves; the second applies the rule that a thief is sold wholly and not in part. Either derivation rules out partial redemption. Just as the thief is sold wholly and not half of him, so the slave is redeemed wholly and not half of him. With the whole-sale rule in force partial redemption is excluded even without the field analogy. -/
namespace Talmud.HebrewSlaveRedeemedInHalves
open Catalog

def paragraph7 : List String := ["(סימן", "עבד", "בית", "חצאי'", "בית", "עבד", "קרובים)", "בעא", "מיניה", "רב", "הונא", "בר", "חיננא", "מרב", "ששת", "עבד", "עברי", "הנמכר", "לעובד", "כוכבים", "נגאל", "לחצאין", "או", "אינו", "נגאל", "לחצאין"]
def paragraph8 : List String := ["גאולתו", "(ויקרא", "כה,", "כו)", "גאולתו", "משדה", "אחוזה", "גמר", "מה", "שדה", "אחוזה", "אינו", "נגאל", "לחצאין", "אף", "האי", "נמי", "אינו", "נגאל", "לחצאין", "או", "דילמא", "לקולא", "אמרינן", "לחומרא", "לא", "אמרינן"]
def paragraph9 : List String := ["א\"ל", "לאו", "אמרת", "התם", "נמכר", "כולו", "ולא", "חציו", "ה\"נ", "נגאל", "כולו", "ולא", "חציו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev redeemableInHalves (fieldAnalogy soldWhole : Bool) : Bool := !fieldAnalogy && !soldWhole

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chinana» then decide ((words.drop 7).take 6 = ["בעא", "מיניה", "רב", "הונא", "בר", "חיננא"]) else
  if p = «rav-sheshet» then decide ((words.drop 13).take 2 = ["מרב", "ששת"]) else
  false

theorem textualCase (f w : Bool) :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 20).take 6 = ["נגאל", "לחצאין", "או", "אינו", "נגאל", "לחצאין"]) ∧
    (redeemableInHalves true w = false ∧ redeemableInHalves f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem consequence  :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 62).take 4 = ["נגאל", "כולו", "ולא", "חציו"]) ∧
    (redeemableInHalves false true = false ∧ redeemableInHalves false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HebrewSlaveRedeemedInHalves
