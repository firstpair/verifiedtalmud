import VerifiedTalmud.Catalog
/-! 5:3:6. He asks about one who says “ten oaths that I am not holding” of a deposit. If he is liable for each oath, ten; if the ten are one oath, one. The question is left open, so both values are stated without deciding. The number is as before; counted as one oath, one offering. -/
namespace Talmud.TenOathsInOne
open Catalog

def words : List String := ["רִבִּי", "חַגַּיי", "בָעֵי.", "עֶשֶׂר", "שְׁבוּעוֹת", "אֵין", "לָךְ", "בְיָדִי.", "מָהוּ."]

abbrev offerings (oaths : Nat) (perOath : Bool) : Nat := if perOath then oaths else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 0).take 2 = ["רִבִּי", "חַגַּיי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 3).take 2 = ["עֶשֶׂר", "שְׁבוּעוֹת"]) ∧
    (offerings 10 true = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 5).take 2 = ["אֵין", "לָךְ"]) ∧
    (offerings 10 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenOathsInOne
