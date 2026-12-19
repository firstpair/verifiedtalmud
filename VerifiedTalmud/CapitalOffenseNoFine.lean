import VerifiedTalmud.Catalog
/-! 3:3:1. None; capital. No money. -/
namespace Talmud.CapitalOffenseNoFine
open Catalog

def words : List String := ["משנה:", "הַבָּא", "עַל", "בִּתּוֹ", "עַל", "בַּת", "בִּתּוֹ", "עַל", "בַּת", "בְּנוֹ", "עַל", "בַּת", "אִשְׁתּוֹ", "עַל", "בַּת", "בְּנָהּ", "עַל", "בַּת", "בִתָּהּ", "אֵין", "לָהֶן", "קְנָס", "מִפְּנֵי", "שֶׁהוּא", "מִתְחַיֵיב", "בְּנַפְשׁוֹ", "שֶׁמִּיתָתוֹ", "בִּידֵי", "בֵית", "דִּין", "וְכָל", "הַמִּתְחַיֵיב", "בְּנַפְשׁוֹ", "אֵינוֹ", "מְשַׁלֵּם", "מָמוֹן", "שֶׁנֶּאֱמַר", "וְלֹא", "יִהְיֶה", "אָסוֹן", "עָנוֹשׁ", "יֵעָנֵשׁ."]

abbrev fine4254 : Bool := false

theorem textualCase  :
    ((words.drop 19).take 7 = ["אֵין", "לָהֶן", "קְנָס", "מִפְּנֵי", "שֶׁהוּא", "מִתְחַיֵיב", "בְּנַפְשׁוֹ"]) ∧
    (fine4254 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 6 = ["וְכָל", "הַמִּתְחַיֵיב", "בְּנַפְשׁוֹ", "אֵינוֹ", "מְשַׁלֵּם", "מָמוֹן"]) ∧
    (fine4254 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CapitalOffenseNoFine
