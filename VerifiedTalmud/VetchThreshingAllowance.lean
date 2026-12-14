import VerifiedTalmud.Catalog
/-! 9:1:12. The flag records that vetch is hung for the threshing animal, as the teaching in Rabbi Shimon’s name describes. Rabbi Yose infers the rule for unconsecrated produce. The model considers only this substitute feed and no other defense. -/
namespace Talmud.VetchThreshingAllowance
open Catalog

def words : List String := ["הַחוֹבֵט", "מְשׁוּבָּח.", "מִן", "מִי", "מְשׁוּבָּח.", "מִן", "הַדָּשׁ.", "הַדָּשׁ", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "תַּנֵּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "תּוֹלֶה", "לָהּ", "כַּרְשִׁינִין", "וְהֵן", "יָפִין", "לָהּ", "מִן", "הַכֹּל.", "אָמַר", "רִבִּי", "יוֹסֵי", "זֹאת", "אוֹמֶרֶת", "עָשָׂה", "כֵן", "בְּחוּלִין", "אֵינוֹ", "עוֹבֵר", "עָלָיו", "מִשּׁוּם", "בַּל", "תַּחְסוֹם."]

abbrev violates (feedsVetch : Bool) := !feedsVetch

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 23).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 15).take 8 = ["תּוֹלֶה", "לָהּ", "כַּרְשִׁינִין", "וְהֵן", "יָפִין", "לָהּ", "מִן", "הַכֹּל."]) ∧
    (violates true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 28).take 9 = ["עָשָׂה", "כֵן", "בְּחוּלִין", "אֵינוֹ", "עוֹבֵר", "עָלָיו", "מִשּׁוּם", "בַּל", "תַּחְסוֹם."]) ∧
    (violates f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.VetchThreshingAllowance
