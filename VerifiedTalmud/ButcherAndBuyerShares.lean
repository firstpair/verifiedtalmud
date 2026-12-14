import VerifiedTalmud.Catalog
/-! 2:5:4. The second flag marks the sciatic sinew as against the forbidden fat. Rabbi Elazar reports the stipulation in Rabbi Hoshaya’s name. There both losses fall on the buyer. The two rules differ only for the fat. -/
namespace Talmud.ButcherAndBuyerShares
open Catalog

def words : List String := ["רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה", "תְּנַיי", "בֵּית", "דִּין", "הוּא", "הַחֵלֶב", "מִשֶּׁל", "טַבָּח", "וְגִיד", "הַנָּשֶׁה", "מִשֶּׁל", "לוֹקֵח.", "הִנְהִיג", "רִבִּי", "אַבָּהוּ", "בְקֵיסָרִין", "שֶׁיְּהוּ", "שְׁנֵיהֶן", "מִשֶּׁל", "לוֹקֵח.", "בְּגִין", "דִּיהֲווֹן", "מַרְבִּין", "טַבָּאוֹת."]

abbrev buyerBears (caesarea sinew : Bool) := caesarea || sinew

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["לָעְזָר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 4).take 1 = ["הוֹשַׁעְיָה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 18).take 1 = ["אַבָּהוּ"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 7 = ["הַחֵלֶב", "מִשֶּׁל", "טַבָּח", "וְגִיד", "הַנָּשֶׁה", "מִשֶּׁל", "לוֹקֵח."]) ∧
    (buyerBears false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 16).take 8 = ["הִנְהִיג", "רִבִּי", "אַבָּהוּ", "בְקֵיסָרִין", "שֶׁיְּהוּ", "שְׁנֵיהֶן", "מִשֶּׁל", "לוֹקֵח."]) ∧
    (buyerBears true s = true ∧ (buyerBears true s ≠ buyerBears false s ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ButcherAndBuyerShares
