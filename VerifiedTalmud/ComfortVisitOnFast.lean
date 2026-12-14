import VerifiedTalmud.Catalog
/-! 3:6:3. The first flag marks the Day of Atonement and the second a Sabbath. Rabbi Ḥizkiya’s own case is cited in support. -/
namespace Talmud.ComfortVisitOnFast
open Catalog

def words : List String := ["תַּנֵּי.", "אֵין", "מַרְאִין", "פָּנִים", "לֹא", "בֵרֹאשׁ", "הַשָּׁנָה", "וְלֹא", "בְיוֹם", "הַכִּיפּוּרִים.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "יוֹם", "הַכִּיפּוּרִים", "שֶׁחָל", "לִהְיוֹת", "בַּשַּׁבָּת", "מַרְאִין", "בּוֹ", "פָנִים.", "כְּהָדָא", "רִבִּי", "חִזְקִיָּה", "הֲוָה", "לֵיהּ", "עוֹבְדָא.", "סְלָקוּן", "רַבָּנִן", "לְגַבֵּיהּ", "מַרְאִין", "פָּנִים", "מֵיחֲמֶיָא", "לֵיהּ", "אַפִּין", "בְּצוֹמָא", "רַבָּא.", "אֲמַר", "לוֹן.", "כְּלוּם", "אָמְרוּ", "אֵין", "מַרְאִין", "פָּנִים", "לֹא", "בֵרֹאשׁ", "הַשָּׁנָה", "וְלֹא", "בְיוֹם", "הַכִּיפּוּרִים", "לֹא", "מִפְּנֵי", "הַתְּפִילָּה.", "שַׁנְיָיא", "הִיא", "יוֹם", "הַכִּיפּוּרִים", "שֶׁחָל", "לִהְיוֹת", "בַּשַּׁבָּת.", "שַׁנְיָיא", "הִיא", "יוֹם", "הַכִּיפּוּרִים", "שֶׁחָל", "לִהְיוֹת", "בַּחוֹל."]

abbrev visits (atonementDay sabbath : Bool) := !atonementDay || sabbath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 12).take 4 = ["שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק."]) else
  if p = «rabbi-hizkiyah» then decide ((words.drop 26).take 1 = ["חִזְקִיָּה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 1).take 9 = ["אֵין", "מַרְאִין", "פָּנִים", "לֹא", "בֵרֹאשׁ", "הַשָּׁנָה", "וְלֹא", "בְיוֹם", "הַכִּיפּוּרִים."]) ∧
    (visits true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 16).take 8 = ["יוֹם", "הַכִּיפּוּרִים", "שֶׁחָל", "לִהְיוֹת", "בַּשַּׁבָּת", "מַרְאִין", "בּוֹ", "פָנִים."]) ∧
    (visits true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ComfortVisitOnFast
