import VerifiedTalmud.Catalog
/-! 5:3:2. In Rabbi Avin’s report from Rabbi Ila, after twelve months the thirty-day interval can be reckoned directly in days. It is exhausted exactly at thirty days or later. Compare carrying over all twelve months with allowing a fresh twelve-month term under her reply. The two calculations diverge exactly while fewer than twelve new months have elapsed. -/
namespace Talmud.IlaIndependentPeriods
open Catalog

def words : List String := ["הלכה:", "נוֹתְנִין", "לִבְתוּלָה", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ.", "תַּנֵּי.", "הַבֶּגֶר", "בְּשָׁעָה", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ.", "אָמַר", "רִבִּי", "הִילָא.", "תַּנֵי", "תַמָּן.", "נוֹתְנִין", "לְבֶגֶר", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "וְנוֹתְנִין", "לָהּ", "קִידּוּשִׁין.", "וּלְאַלְמָנָה", "שְׁלֹשִׁים", "יוֹם.", "תַּנִינָן", "נוֹתְנִין", "לִבְתוּלָה", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "וְאַתְּ", "אָמַר", "אָכֵין.", "רִבִּי", "אָבִין", "בּשֵׁם", "רִבִּי", "הִילָא.", "לְאַחַר", "בּוֹגְרָהּ", "שֶׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "נוֹתְנִין", "לָהּ", "קִידּוּשִׁין", "שְׁלֹשִׁים", "יוֹם.", "עָשָׂת", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "לִפְנֵי", "הָרִאשׁוֹן", "וְאַחַר", "כָּךְ", "בָּא", "הַשֵּׁינִי.", "אָמַר", "לָהּ.", "לֹא", "כְבָר", "הֵימַנְתִּי.", "יְכוֹלָה", "הִיא", "לוֹמַר.", "חִיבָּתוֹ", "עָלַי", "מִן", "הַבָּחוּר.", "הוּא", "אַלְמוֹן", "וְהִיא", "בְתוּלָה", "וְהוּא", "בְּעָא", "מֵיסַב.", "יְכוֹלָה", "הִיא", "לוֹמַר.", "חִיבָּתוֹ", "עָלַי", "מִן", "הַבָּחוּר.", "הוּא", "בָחוּר", "וְהִיא", "אַלְמָנָה", "וְהִיא", "בְּעָיָא", "מֵיסַב.", "יָכוֹל", "הוּא", "מֵימַר.", "חִיבָתָהּ", "עָלַי", "יוֹתֵר", "מִבְּתוּלָה.", "הִיא", "קְטַנָּה", "וְרוֹצָה", "לְהַגְדִּיל", "שׁוֹמְעִין", "לָהּ."]

def outstanding (period credited : Nat) := period - credited

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 13).take 2 = ["רִבִּי", "הִילָא."]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 37).take 2 = ["רִבִּי", "אָבִין"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 42).take 10 = ["לְאַחַר", "בּוֹגְרָהּ", "שֶׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "נוֹתְנִין", "לָהּ", "קִידּוּשִׁין", "שְׁלֹשִׁים", "יוֹם."]) ∧
    (outstanding 30 d = 0 ↔ 30 ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold outstanding
  omega

theorem consequence (m : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 52).take 10 = ["עָשָׂת", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ", "לִפְנֵי", "הָרִאשׁוֹן", "וְאַחַר", "כָּךְ", "בָּא", "הַשֵּׁינִי."] ∧
     (words.drop 67).take 7 = ["יְכוֹלָה", "הִיא", "לוֹמַר.", "חִיבָּתוֹ", "עָלַי", "מִן", "הַבָּחוּר."]) ∧
    (outstanding 12 (12+m) ≠ outstanding 12 m ↔ m < 12) := by
  refine ⟨by decide, ?_⟩
  unfold outstanding
  omega

end Talmud.IlaIndependentPeriods
