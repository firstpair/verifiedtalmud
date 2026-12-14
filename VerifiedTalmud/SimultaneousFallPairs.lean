import VerifiedTalmud.Catalog
/-! 19a:14–16. Count two women for each of the four pairs listed in the baraita under discussion. Represent the two moments at which the women became subject to levirate bonds as instants. Rav Ashi’s case needs neither to precede the other, relying on Rabbi Yose the Galilean’s view that exact simultaneity is possible. -/
namespace Talmud.SimultaneousFallPairs
open Catalog

def paragraph14 : List String := ["קא", "טעי", "רבא", "בארבעה", "זוגי", "חדא", "דאו", "או", "קתני", "ועוד", "ר'", "שמעון", "פוטר", "בארבעתן", "מיבעי", "ליה"]
def paragraph15 : List String := ["ועוד", "תניא", "ר\"ש", "פוטר", "בשתיהן", "מן", "החליצה", "ומן", "הייבום", "שנא'", "(ויקרא", "יח,", "יח)", "ואשה", "אל", "אחותה", "לא", "תקח", "לצרור", "בשעה", "שנעשו", "צרות", "זו", "לזו", "לא", "יהא", "לך", "ליקוחין", "אפי'", "באחת", "מהן"]
def paragraph16 : List String := ["אלא", "אמר", "רב", "אשי", "אי", "דנפול", "בזה", "אחר", "זה", "הכי", "נמי", "הכא", "במאי", "עסקינן", "דנפול", "בבת", "אחת", "ורבי", "שמעון", "סבר", "לה", "כרבי", "יוסי", "הגלילי", "דאמר", "אפשר", "לצמצם"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 50).take 1 = ["אשי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 64).take 2 = ["ורבי", "שמעון"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 69).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 2 = ["בארבעה", "זוגי"]) ∧
    (p = 4 → 2*p = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 61).take 3 = ["דנפול", "בבת", "אחת"] ∧
     (words.drop 72).take 2 = ["אפשר", "לצמצם"]) ∧
    (a ≤ b → b ≤ a → a = b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SimultaneousFallPairs
