import VerifiedTalmud.Catalog
/-! 10b:3. The first flag marks donations, the second charity. Moses asks how the horn of Israel will be raised; with neither it is not. The first flag marks the passage “When you raise” (Exodus 30:12), the second the giving it describes. God answers: by “When you raise”, that is, by the giving the passage commands. -/
namespace Talmud.MosesAsksHowIsraelIsExalted
open Catalog

def words : List String := ["א\"ר", "אבהו", "אמר", "משה", "לפני", "הקב\"ה", "רבונו", "של", "עולם", "במה", "תרום", "קרן", "ישראל", "אמר", "לו", "בכי", "תשא"]

abbrev hornRaised (donations charity : Bool) : Bool := donations || charity
abbrev exaltedBy (kiTisa giving : Bool) : Bool := kiTisa && giving

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אבהו"]) else
  if p = «moses» then decide ((words.drop 3).take 1 = ["משה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «moses» = true ∧
     (words.drop 9).take 4 = ["במה", "תרום", "קרן", "ישראל"]) ∧
    (hornRaised d true = true ∧ hornRaised false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «moses» = true ∧
     (words.drop 13).take 4 = ["אמר", "לו", "בכי", "תשא"]) ∧
    (exaltedBy true g = g ∧ exaltedBy false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MosesAsksHowIsraelIsExalted
