import VerifiedTalmud.Catalog
/-! 2:6:9. Rabbi Yose here is taken as the colleague of Rabbi Yona before whom Rabbi Ḥaggai regularly asks. It is not explicit but is covered by the closing clause. -/
namespace Talmud.KoyMatingQuestion
open Catalog

def words : List String := ["רִבִּי", "חַגַּיי", "בָּעֵא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "לָמָּה", "לֹא", "תַנִּינָן", "הָרוֹבַע", "וְהַנִּרְבַּע", "מִמֶּינּוּ", "חַיָיב.", "אָמַר", "לֵיהּ", "תַנֶיתַהּ", "בְּסוֹפָהּ", "וּשְׁאָר", "כָּל", "דְּרָכָיו", "שָׁוִין", "לַחָיָּה", "וְלַבְּהֵמָה."]

abbrev asked (p : Person) : Option Person := if p = «rabbi-haggai» then some «rabbi-yose-b-zevida» else none
abbrev taught (explicit inClosingClause : Bool) := explicit || inClosingClause

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 0).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 4).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 0).take 6 = ["רִבִּי", "חַגַּיי", "בָּעֵא", "קוֹמֵי", "רִבִּי", "יוֹסֵי."]) ∧
    (asked «rabbi-haggai» = some «rabbi-yose-b-zevida») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 17).take 6 = ["וּשְׁאָר", "כָּל", "דְּרָכָיו", "שָׁוִין", "לַחָיָּה", "וְלַבְּהֵמָה."]) ∧
    (taught false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.KoyMatingQuestion
