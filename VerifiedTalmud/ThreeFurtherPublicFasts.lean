import VerifiedTalmud.Catalog
/-! 1:6:1. Track only the supplementary decree in this Mishnah. Both the end of the earlier series and the absence of rain are required. Assume one closure on each additional fast day and count only days within this new series. -/
namespace Talmud.ThreeFurtherPublicFasts
open Catalog

def words : List String := ["משנה:", "עָבְרוּ", "אֵילּוּ", "וְלֹא", "נַעֲנוּ", "בֵּית", "דִּין", "גּוֹזְרִין", "עוֹד", "שָׁלֹש", "תַּעֲנִיּוֹת", "עַל", "הַצִּבּוּר.", "אוֹכְלִין", "וְשׁוֹתִין", "מִבְּעוֹד", "יוֹם", "וַאֲסוּרִין", "בִּמְלָאכָה", "וּבִרְחִיצָה", "וּבְסִיכָה", "וּבִנְעִילַת", "הַסַּנְדָּל", "וּבְתַשְּׁמִישׁ", "הַמִּטָּה", "וְנוֹעֲלִין", "אֶת", "הַמֶּרְחֲצָאוֹת."]

abbrev decree1825 (elapsed answered : Bool) (prior : Nat) := if elapsed && !answered then prior + 3 else prior

theorem textualCase (e a : Bool) (prior : Nat) :
    ((words.drop 1).take 12 = ["עָבְרוּ", "אֵילּוּ", "וְלֹא", "נַעֲנוּ", "בֵּית", "דִּין", "גּוֹזְרִין", "עוֹד", "שָׁלֹש", "תַּעֲנִיּוֹת", "עַל", "הַצִּבּוּר."]) ∧
    (prior < decree1825 e a prior ↔ e = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> simp [decree1825]

theorem consequence (n : Nat) :
    ((words.drop 8).take 5 = ["עוֹד", "שָׁלֹש", "תַּעֲנִיּוֹת", "עַל", "הַצִּבּוּר."] ∧
     (words.drop 25).take 3 = ["וְנוֹעֲלִין", "אֶת", "הַמֶּרְחֲצָאוֹת."]) ∧
    (decree1825 true false n - n = 3) := by
  refine ⟨by decide, ?_⟩
  simp [decree1825]

end Talmud.ThreeFurtherPublicFasts
