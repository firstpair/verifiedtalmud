import VerifiedTalmud.Catalog
/-! 2:1:1. Express the payment in half-units of the original currency. For the stated kicking or scattered-pebble case, count the loss in the half-rate column. Two copies of that payment equal full compensation. The hoof breaks the first directly. Fragments break the next. Full payment on both exceeds the stated total by half the loss on the second alone. -/
namespace Talmud.TheVesselBrokenByTheFirstVessel
open Catalog

def words : List String := ["משנה:", "כֵּיצַד", "הָרֶגֶל", "מוּעֶדֶת", "לְשַׁבֵּר", "בְּדֶרֶךְ", "הִילּוּכָהּ.", "הַבְּהֵמָה", "מוּעֶדֶת", "לְהַלֵּךְ", "כְּדַרְכָּהּ", "וּלְשַׁבֵּר.", "הָיְתָה", "מְבַעֶטֶת", "אוֹ", "שֶׁהָיוּ", "צְרוֹרוֹת", "מְנַתְּזִין", "מִתַּחַת", "רַגְלֶיהָ", "וְשִׁיבְּרָה", "אֶת", "הַכֵּלִים", "מְשַׁלֵּם", "חֲצִי", "נֶזֶק.", "דָּרְסָה", "עַל", "הַכֵּלִי", "וּשְׁבָרַתּוּ", "וְנָפַל", "עַל", "כֵּלִי", "אַחֵר", "וּשְׁבָרוֹ", "עַל", "הָרִאשׁוֹן", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם", "וְעַל", "הָאַחֲרוֹן", "מְשַׁלֵּם", "חֲצִי", "נֶזֶק."]

abbrev units1002 (direct indirect : Nat) := 2 * direct + indirect

theorem textualCase (loss : Nat) :
    ((words.drop 12).take 14 = ["הָיְתָה", "מְבַעֶטֶת", "אוֹ", "שֶׁהָיוּ", "צְרוֹרוֹת", "מְנַתְּזִין", "מִתַּחַת", "רַגְלֶיהָ", "וְשִׁיבְּרָה", "אֶת", "הַכֵּלִים", "מְשַׁלֵּם", "חֲצִי", "נֶזֶק."]) ∧
    (2 * units1002 0 loss = units1002 loss 0) := by
  refine ⟨by decide, ?_⟩
  unfold units1002
  omega

theorem consequence (a b : Nat) :
    ((words.drop 35).take 10 = ["עַל", "הָרִאשׁוֹן", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם", "וְעַל", "הָאַחֲרוֹן", "מְשַׁלֵּם", "חֲצִי", "נֶזֶק."]) ∧
    (units1002 a b + units1002 0 b = units1002 (a+b) 0 ∧ (units1002 a b = units1002 (a+b) 0 ↔ b = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold units1002
  omega

end Talmud.TheVesselBrokenByTheFirstVessel
