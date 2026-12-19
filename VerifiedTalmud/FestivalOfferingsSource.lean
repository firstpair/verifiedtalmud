import VerifiedTalmud.Catalog
/-! 1:3:1. The flag says whose view; nonsacred. From tithe. -/
namespace Talmud.FestivalOfferingsSource
open Catalog

def words : List String := ["משנה:", "עוֹלוֹת", "בַּמּוֹעֵד", "בָּאוֹת", "מִן", "הַחוּלִין", "וּשְׁלָמִים", "מִן", "הַמַּעֲשֵׁר.", "בְּיוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁל", "חָג", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "מִן", "הַחוּלִין.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "מִן", "הַמַּעֲשֵׂר:"]

abbrev fromTithe4251 (hillel : Bool) : Bool := hillel

theorem textualCase  :
    ((words.drop 9).take 10 = ["בְּיוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁל", "חָג", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "מִן", "הַחוּלִין."]) ∧
    (fromTithe4251 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "מִן", "הַמַּעֲשֵׂר:"]) ∧
    (fromTithe4251 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FestivalOfferingsSource
