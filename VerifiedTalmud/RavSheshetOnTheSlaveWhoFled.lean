import VerifiedTalmud.Catalog
/-! 17a:1–2. The flags mark that the slave fled and that the Jubilee freed him. A slave who fell ill goes free in the seventh year without making up time, and receives his gift. Rav Sheshet says the case is one who fled and the Jubilee arrived, freeing him; although the Jubilee freed him, as a fugitive he gets no gift. -/
namespace Talmud.RavSheshetOnTheSlaveWhoFled
open Catalog

def paragraph1 : List String := ["יכול", "אפילו", "חלה", "ת\"ל", "(שמות", "כא,", "ב)", "ובשביעית", "יצא"]
def paragraph2 : List String := ["אמר", "רב", "ששת", "הכא", "במאי", "עסקינן", "כגון", "שברח", "ופגע", "בו", "יובל", "מהו", "דתימא", "הואיל", "ואפיק", "ליה", "יובל", "שילוחו", "מעמך", "קרינן", "ביה", "ולא", "ניקנסיה", "ונעניק", "ליה", "קמ\"ל"]

def words : List String := paragraph1 ++ paragraph2
abbrev receivesGift (fled jubileeFreed : Bool) : Bool := !fled

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 11).take 1 = ["ששת"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 9 = ["יכול", "אפילו", "חלה", "ת\"ל", "(שמות", "כא,", "ב)", "ובשביעית", "יצא"]) ∧
    (receivesGift false j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 12).take 8 = ["הכא", "במאי", "עסקינן", "כגון", "שברח", "ופגע", "בו", "יובל"]) ∧
    (receivesGift true j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.RavSheshetOnTheSlaveWhoFled
