import VerifiedTalmud.Catalog
/-! 33b:8–10. The flags mark a capital case, a case of exile and a case of lashes. Rabbi Zeira asks Rav Sheshet; the answer derives exile from the repeated word “murderer”. The flags are as before. Lashes are derived from the repeated word “wicked”; a case with none of the three is outside the rule. -/
namespace Talmud.ExileAndLashesLikeCapitalCases
open Catalog

def paragraph8 : List String := ["בעא", "מניה", "רבי", "זירא", "מרב", "ששת", "חייבי", "גליות", "(מניין)", "אתיא", "רוצח", "רוצח"]
def paragraph9 : List String := ["חייבי", "מלקיות", "(מניין)", "אתיא", "רשע", "רשע"]
def paragraph10 : List String := ["תניא", "נמי", "הכי", "חייבי", "גליות", "מניין", "אתיא", "רוצח", "רוצח", "חייבי", "מלקות", "מניין", "אתיא", "רשע", "רשע:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev capitalProcedure (capital exile lashes : Bool) : Bool := capital || exile || lashes

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 4 = ["רבי", "זירא", "מרב", "ששת"]) else
  if p = «rav-sheshet» then decide ((words.drop 4).take 3 = ["מרב", "ששת", "חייבי"]) else
  false

theorem textualCase (c l : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 9).take 3 = ["אתיא", "רוצח", "רוצח"]) ∧
    (capitalProcedure c true l = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

theorem consequence (c e : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 15).take 3 = ["אתיא", "רשע", "רשע"]) ∧
    (capitalProcedure c e true = true ∧ capitalProcedure false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.ExileAndLashesLikeCapitalCases
