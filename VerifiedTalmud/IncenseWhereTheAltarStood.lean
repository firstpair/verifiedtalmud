import VerifiedTalmud.Catalog
/-! 59a:16. The flags mark that the altar was uprooted and that the offering is incense. With the altar in place, everything may be offered. Same flags. Incense is burned in the altar’s place even when it is uprooted; the contrasting ruling about slaughtered animals, cited before these words, is modeled only as the case without incense. -/
namespace Talmud.IncenseWhereTheAltarStood
open Catalog

def words : List String := ["והאמר", "רב", "גידל", "אמר", "רב", "מזבח", "שנעקר", "מקטירין", "קטרת", "במקומו"]

abbrev mayOffer (uprooted incense : Bool) : Bool := incense || !uprooted

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 1).take 3 = ["רב", "גידל", "אמר"]) else
  if p = «rav» then decide ((words.drop 2).take 3 = ["גידל", "אמר", "רב"]) else
  false

theorem textualCase (i u : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 2 = ["מזבח", "שנעקר"]) ∧
    (mayOffer false i = true ∧ mayOffer u true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases u <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 3 = ["מקטירין", "קטרת", "במקומו"]) ∧
    (mayOffer true false = false ∧ mayOffer true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IncenseWhereTheAltarStood
