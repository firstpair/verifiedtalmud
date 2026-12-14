import VerifiedTalmud.Catalog
/-! 54a:11–12. The flags mark a person and vessels, each excluded by one word. Count the donkey of the pit for Rabbi Yehuda and the sheep of the lost object. -/
namespace Talmud.OxAndDonkeyOfThePit
open Catalog

def paragraph11 : List String := ["אמר", "קרא", "שור", "ולא", "אדם", "חמור", "ולא", "כלים", "ולרבי", "יהודה", "דקא", "מרבי", "להו", "לכלים", "בשלמא", "שור", "ממעט", "ביה", "אדם", "אלא", "חמור", "מאי", "ממעט", "ביה"]
def paragraph12 : List String := ["אלא", "אמר", "רבא", "חמור", "דבור", "לרבי", "יהודה", "ושה", "דאבידה", "לדברי", "הכל", "קשיא:"]

def words : List String := paragraph11 ++ paragraph12
abbrev pitLiable (person vessel : Bool) := !person && !vessel

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 24).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 3 = ["ולרבי", "יהודה", "דקא"]) else
  false

theorem textualCase (p v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 6 = ["שור", "ולא", "אדם", "חמור", "ולא", "כלים"]) ∧
    (pitLiable p v = true ↔ p = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases v <;> decide

theorem consequence (pit lost : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 9 = ["חמור", "דבור", "לרבי", "יהודה", "ושה", "דאבידה", "לדברי", "הכל", "קשיא:"]) ∧
    (pit = 1 → lost = 1 → pit + lost = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OxAndDonkeyOfThePit
