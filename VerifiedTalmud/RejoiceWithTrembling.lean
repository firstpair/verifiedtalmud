import VerifiedTalmud.Catalog
/-! 5:1:7. The flags record trembling and rejoicing. The verse joins rejoicing to trembling. This applies the same test when trembling is present. It does not define the gravity required by the Mishnah. -/
namespace Talmud.RejoiceWithTrembling
open Catalog

def words : List String := ["אֵין", "עוֹמְדִין", "לְהִתְפַּלֵּל", "אֶלָּא", "מִתּוֹךְ", "כּוֹבֶד", "רֹאשּׁ.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר", "הִשְׁתַּחֲווּ", "לַיי", "בְּהַדְרַת", "קוֹדֶשׁ", "בְּחֶרְדַת", "קוֹדֶשׁ.", "רִבִּי", "יוֹסֵי", "בֶּן", "חְנִינָא", "אָמַר", "עִבְדּוּ", "אֶת", "יי", "בְּיִרְאָה", "וְגִילוּ", "בִרְעָדָה.", "אָמַר", "רִבִּי", "אָחָא", "לִכְשֶׁיָּבוֹא", "יוֹם", "רְעָדָה", "תָגִילוּ."]

abbrev proper (trembling rejoicing : Bool) := !rejoicing || trembling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 8).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 19).take 3 = ["יוֹסֵי", "בֶּן", "חְנִינָא"]) else
  false

theorem textualCase (t r : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 23).take 6 = ["עִבְדּוּ", "אֶת", "יי", "בְּיִרְאָה", "וְגִילוּ", "בִרְעָדָה."]) ∧
    (proper t r = false ↔ r = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 7 = ["אֵין", "עוֹמְדִין", "לְהִתְפַּלֵּל", "אֶלָּא", "מִתּוֹךְ", "כּוֹבֶד", "רֹאשּׁ."]) ∧
    (proper true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RejoiceWithTrembling
