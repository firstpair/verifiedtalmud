import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31b:10. Read the single name and the longer patronymic as alternative transmissions. Both versions attribute to Rabbi Yoḥanan the reason of adorning Jerusalem’s markets with fruit. -/
namespace Talmud.TwoReportersOfTheMarketRationale
open Catalog

def words : List String := ["ואמר", "עולא", "ואיתימא", "רבה", "בר", "עולא", "א\"ר", "יוחנן", "מה", "טעם", "כדי", "לעטר", "שוקי", "ירושלים", "בפירות"]

abbrev short215 := (words.drop 1).take 1
abbrev long215 := (words.drop 3).take 3
abbrev reporters215 := (["עולא"], ["רבה","בר","עולא"])
abbrev transmission215 (alternate : Bool) := (if alternate then reporters215.2 else reporters215.1, words.drop 6)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rabbah-bar-ulla» then decide ((words.drop 3).take 3 = ["רבה", "בר", "עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbah-bar-ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["ואמר", "עולא", "ואיתימא", "רבה", "בר", "עולא"]) ∧
    (short215 = reporters215.1 ∧ long215 = reporters215.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbah-bar-ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 9 = ["א\"ר", "יוחנן", "מה", "טעם", "כדי", "לעטר", "שוקי", "ירושלים", "בפירות"]) ∧
    ((transmission215 a).2 = ["א\"ר","יוחנן","מה","טעם","כדי","לעטר","שוקי","ירושלים","בפירות"]) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoReportersOfTheMarketRationale
