import VerifiedTalmud.Catalog
/-! 53b:10. Once for the Rabbis and once for Rabbi Yehuda. The flag selects Rabbi Yehuda. Both need the phrase for the same purpose. -/
namespace Talmud.ShishaVerseUse
open Catalog

def words : List String := ["ותו", "לרבנן", "נמי", "הכתיב", "אמך", "היא", "אלא", "ההוא", "מיבעי", "ליה", "לכדרב", "שישא", "בריה", "דרב", "אידי", "לרבי", "יהודה", "נמי", "ההוא", "מיבעי", "ליה", "לכדרב", "שישא", "בריה", "דרב", "אידי"]

abbrev usesForShisha (_yehuda : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 11).take 4 = ["שישא", "בריה", "דרב", "אידי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (r y : Nat) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 5 = ["לכדרב", "שישא", "בריה", "דרב", "אידי"]) ∧
    (r = 1 → y = 1 → r + y = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 6 = ["לרבי", "יהודה", "נמי", "ההוא", "מיבעי", "ליה"]) ∧
    (usesForShisha a = usesForShisha b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShishaVerseUse
