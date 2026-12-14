import VerifiedTalmud.Catalog
/-! 54b:4. Rabbi Abbahu, as Rabbi Yoḥanan explained to him: “for sustenance” adds a source, so if it falls short he must still feed her. The flags mark the wording “for sustenance” and a shortfall. “As sustenance” fixes the land as her only source, so a request for more fails. The flags mark the wording “as sustenance” and a request for more. -/
namespace Talmud.LandForSustenance
open Catalog

def words : List String := ["אמר", "רבי", "אבהו", "לדידי", "מפרשא", "לי", "מיניה", "דרבי", "יוחנן", "אמר", "למזונות", "ריבה", "לה", "מזונות", "אמר", "במזונות", "קצץ", "לה", "מזונות:"]

abbrev mayClaimMore (forSustenance insufficient : Bool) := forSustenance && insufficient
abbrev fixedSource (asSustenance moreRequested : Bool) := !(asSustenance && moreRequested)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 3 = ["מיניה", "דרבי", "יוחנן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 4 = ["למזונות", "ריבה", "לה", "מזונות"]) ∧
    (mayClaimMore true i = i ∧ mayClaimMore false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 4 = ["אמר", "במזונות", "קצץ", "לה"]) ∧
    (fixedSource true m = !m ∧ fixedSource false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LandForSustenance
