import VerifiedTalmud.Catalog
/-! 76b:12. The first flag marks a place that applies the restriction strictly (the West, Neharde’a), the second a minor post. Elsewhere converts were appointed. The flags are as before. In the West not even an overseer of measures was appointed from them, and in Neharde’a not even a supervisor of water channels. -/
namespace Talmud.ConvertsInAuthority
open Catalog

def words : List String := ["רבי", "זירא", "מטפל", "בהו", "רבה", "בר", "אבוה", "מטפל", "בהו", "במערבא", "אפילו", "ריש", "כורי", "לא", "מוקמי", "מינייהו", "בנהרדעא", "אפי'", "ריש", "גרגותא", "לא", "מוקמי", "מינייהו"]

abbrev appointable (strictPlace minorPost : Bool) := !strictPlace || (minorPost && !strictPlace)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["רבי", "זירא", "מטפל"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 4).take 4 = ["רבה", "בר", "אבוה", "מטפל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 0).take 9 = ["רבי", "זירא", "מטפל", "בהו", "רבה", "בר", "אבוה", "מטפל", "בהו"]) ∧
    (appointable false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 9).take 7 = ["במערבא", "אפילו", "ריש", "כורי", "לא", "מוקמי", "מינייהו"]) ∧
    (appointable true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ConvertsInAuthority
