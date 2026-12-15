import VerifiedTalmud.Catalog
/-! 18b:9–10. The flag marks that applying dayo would refute the a fortiori inference. Rabbi Tarfon rejects dayo exactly then. In 18b:10 the Gemara answers that he rejects dayo only where it would refute the inference; otherwise he accepts it. -/
namespace Talmud.TarfonRejectsDayoOnlyWhenItRefutes
open Catalog

def paragraph9 : List String := ["והא", "רבי", "טרפון", "לית", "ליה", "דיו"]
def paragraph10 : List String := ["כי", "לית", "ליה", "דיו", "היכא", "דמפריך", "קל", "וחומר", "היכא", "דלא", "מפריך", "ק\"ו", "אית", "ליה", "דיו"]

def words : List String := paragraph9 ++ paragraph10
abbrev acceptsDayo (dayoRefutes : Bool) : Bool := !dayoRefutes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 2).take 1 = ["טרפון"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 0).take 6 = ["והא", "רבי", "טרפון", "לית", "ליה", "דיו"]) ∧
    (acceptsDayo r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 6).take 8 = ["כי", "לית", "ליה", "דיו", "היכא", "דמפריך", "קל", "וחומר"]) ∧
    (acceptsDayo false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TarfonRejectsDayoOnlyWhenItRefutes
