import VerifiedTalmud.Catalog
/-! 8:1:1. False denotes the oath branch and true payment for the cases listed in the Mishnah. The first two flags distinguish the borrower and the intermediate pair. The paid guardian and renter share a branch for theft or loss and another for breakage, capture or death. -/
namespace Talmud.FourGuardiansAndThreeLiabilityPatterns
open Catalog

def words : List String := ["משנה:", "אַרְבָּעָה", "שׁוֹמְרִין", "הֵן", "שׁוֹמֵר", "חִנָּם", "וְהַשּׁוֹאֵל", "נוֹשֵׂא", "שָׂכָר", "וְהַשּׂוֹכֵר.", "שׁוֹמֵר", "חִנָּם", "נִשְׁבָּע", "עַל", "הַכֹּל", "וְהַשּׁוֹאֵל", "מְשַׁלֵּם", "אֶת", "הַכֹּל.", "נוֹשֵׂא", "שָׂכָר", "וְהַשֹּוֹכֵר", "נִשְׁבָּעִים", "עַל", "הַשֶּׁבֶר", "וְעַל", "הַשְּׁבוּיָה", "וְעַל", "הַמִּיתָה", "וּמְשַׁלְּמִין", "אֶת", "הָאֲבֵידָה", "וְאֶת", "הַגְּנֵיבָה:"]

abbrev pays71 (borrower paidOrRenter theftOrLoss : Bool) := borrower || (paidOrRenter && theftOrLoss)

theorem textualCase (t : Bool) :
    ((words.drop 10).take 9 = ["שׁוֹמֵר", "חִנָּם", "נִשְׁבָּע", "עַל", "הַכֹּל", "וְהַשּׁוֹאֵל", "מְשַׁלֵּם", "אֶת", "הַכֹּל."]) ∧
    (pays71 false false t = false ∧ pays71 true false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 19).take 15 = ["נוֹשֵׂא", "שָׂכָר", "וְהַשֹּוֹכֵר", "נִשְׁבָּעִים", "עַל", "הַשֶּׁבֶר", "וְעַל", "הַשְּׁבוּיָה", "וְעַל", "הַמִּיתָה", "וּמְשַׁלְּמִין", "אֶת", "הָאֲבֵידָה", "וְאֶת", "הַגְּנֵיבָה:"]) ∧
    ((pays71 false true t = pays71 true false t ↔ t = true) ∧ (pays71 false true t = pays71 false false t ↔ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FourGuardiansAndThreeLiabilityPatterns
