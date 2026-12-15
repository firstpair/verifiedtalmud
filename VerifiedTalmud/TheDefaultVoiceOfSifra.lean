import VerifiedTalmud.Catalog
/-! 137a:1. Use the reported general attribution as a default within this collection. Assume an explicit attribution takes precedence. An explicit attribution to the same sage gives a second possible input. -/
namespace Talmud.TheDefaultVoiceOfSifra
open Catalog

def words : List String := ["וסתם", "ספרא", "רבי", "יהודה"]

abbrev assignSage (explicitName : Option Person) := explicitName.getD «rabbi-yehudah-b-ilai»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["וסתם", "ספרא", "רבי", "יהודה"]) ∧
    (assignSage none = «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 2 = ["וסתם", "ספרא"]) ∧
    (assignSage (some «rabbi-yehudah-b-ilai») = assignSage none ∧ some «rabbi-yehudah-b-ilai» ≠ (none : Option Person)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDefaultVoiceOfSifra
