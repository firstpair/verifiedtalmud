import VerifiedTalmud.Catalog
/-! 4:11:4. A true flag marks the priestly blessing. Other passages are outside this statement. The reason given is that the blessing was given for blessing. The model has only this distinction. -/
namespace Talmud.PriestlyBlessingUntranslated
open Catalog

def words : List String := ["וְאַתְיָיא", "כַּהִיא", "דְאָמַר", "רִבִּי", "חֶלְבּוֹ", "בְשֵׁם", "רַב", "חוּנָה.", "בִּרְכוֹת", "כֹּהֶנִים", "נִקְרָאוֹת", "וְלֹא", "מִיתַּרְגְּמוֹת.", "רִבִּי", "בָּא", "בַּר", "כֹּהֵן", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵה.", "מַה", "טַעַם.", "אָמַר", "לֵיהּ.", "כֹּה", "תְבָרֲכוּ.", "לִבְרָכָה", "נִיתְנָה.", "לֹא", "נִיתְנָה", "לִקֵרִיאָה."]

abbrev translated (blessing : Bool) := !blessing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 4).take 1 = ["חֶלְבּוֹ"]) else
  if p = «rav-huna» then decide ((words.drop 7).take 1 = ["חוּנָה."]) else
  if p = «rebbi-abba-b-cohen» then decide ((words.drop 14).take 3 = ["בָּא", "בַּר", "כֹּהֵן"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 20).take 1 = ["יוֹסֵה."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 8).take 5 = ["בִּרְכוֹת", "כֹּהֶנִים", "נִקְרָאוֹת", "וְלֹא", "מִיתַּרְגְּמוֹת."]) ∧
    (translated true = false ∧ (translated b = true ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 27).take 5 = ["לִבְרָכָה", "נִיתְנָה.", "לֹא", "נִיתְנָה", "לִקֵרִיאָה."]) ∧
    (translated a = translated b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PriestlyBlessingUntranslated
