import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10b:18. Three speakers are named (Rava bar Sheila, Rav Mattana, Shmuel), so the report passed twice from one to the next. The chain is listed from the last teller to the first; the earliest named source is Shmuel. -/
namespace Talmud.MagreifaChainOfThree
open Catalog

def words : List String := ["אמר", "רבא", "בר", "שילא", "אמר", "רב", "מתנה", "אמר", "שמואל", "מגריפה", "היתה", "במקדש"]

abbrev relays (speakers : Nat) : Nat := speakers - 1
abbrev origin (chain : List Person) : Option Person := chain.getLast?

def inPassage (p : Person) : Bool :=
  if p = «rava-b-sheila» then decide ((words.drop 1).take 3 = ["רבא", "בר", "שילא"]) else
  if p = «rav-matenah» then decide ((words.drop 5).take 2 = ["רב", "מתנה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rava-b-sheila» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 7 = ["אמר", "רבא", "בר", "שילא", "אמר", "רב", "מתנה"]) ∧
    (s = 3 → relays s = 2) := by
  refine ⟨by decide, ?_⟩
  unfold relays
  omega

theorem consequence  :
    (inPassage «rava-b-sheila» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 5 = ["אמר", "שמואל", "מגריפה", "היתה", "במקדש"]) ∧
    (origin [«rava-b-sheila», «rav-matenah», «shmuel-(amora)»] = some «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MagreifaChainOfThree
