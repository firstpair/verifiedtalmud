import VerifiedTalmud.Catalog
/-! 95b:10. The first flag marks Rabbi Yehuda’s view, the second the kneading and baking. For him every stage is inside the courtyard. Rabbi Shimon, the other party, allows the baking outside; both read David’s words to Aḥimelech. Rabbi Abbahu bar Kahana, who says so, has no catalog entry. -/
namespace Talmud.ShowbreadMadeInside
open Catalog

def words : List String := ["ר'", "יהודה", "אומר", "כל", "מעשיהן", "בפנים", "[וכו']:", "אמר", "רבי", "אבהו", "בר", "כהנא", "ושניהן", "מקרא", "אחד", "דרשו", "(שמואל", "א", "כא,", "ו)", "והוא", "דרך", "חול", "אף", "כי", "היום", "יקדש", "בכלי"]

abbrev madeInside (yehudaView bakingStage : Bool) : Bool := yehudaView || !bakingStage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 3 = ["כל", "מעשיהן", "בפנים"]) ∧
    (madeInside true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 4 = ["ושניהן", "מקרא", "אחד", "דרשו"]) ∧
    (madeInside false true = false ∧ madeInside false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShowbreadMadeInside
