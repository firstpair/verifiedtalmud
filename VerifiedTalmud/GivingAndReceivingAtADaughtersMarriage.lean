import VerifiedTalmud.Catalog
/-! 6:6:2. The preceding mishna compares with the first marriage. For the Sages’ objection, fix the magnitude and count only money passing out of the estate. Compare otherwise identical transfers within the means of the estate. This illustrates the objection without fixing a statutory award. -/
namespace Talmud.GivingAndReceivingAtADaughtersMarriage
open Catalog

def words : List String := ["הלכה:", "יְתוֹמָה", "שֶׁהִשִּׂיאַתָּה", "אִמָּהּ", "אוֹ", "אַחֶיהָ", "כול׳.", "כֵּינִי", "מַתְנִיתָא.", "אִם", "הִשִּׂיאוּ", "אֶת", "הַבַּת", "הָרִאשׁוֹנָה", "יִינָּתֵן.", "דִּבְרֵי", "חֲכָמִים.", "שֶׁפְּעָמִים", "שֶׁאָדָם", "מַשִּׂיא", "אֶת", "בִּתּוֹ", "וְנוֹתֵן", "עָלֶיהָ", "מָעוֹת.", "וּפְעָמִים", "שֶׁאָדָם", "מַשִּׂיא", "אֶת", "בִּתּוֹ", "וְנוֹטֵל", "עָלֶיהָ", "מָעוֹת."]

abbrev outlay1073 (prior : Nat) (gives : Bool) := if gives then prior else 0
abbrev after1073 (estate amount : Nat) (gives : Bool) := if gives then estate - amount else estate + amount

theorem textualCase (n : Nat) :
    ((words.drop 9).take 6 = ["אִם", "הִשִּׂיאוּ", "אֶת", "הַבַּת", "הָרִאשׁוֹנָה", "יִינָּתֵן."] ∧
     (words.drop 17).take 16 = ["שֶׁפְּעָמִים", "שֶׁאָדָם", "מַשִּׂיא", "אֶת", "בִּתּוֹ", "וְנוֹתֵן", "עָלֶיהָ", "מָעוֹת.", "וּפְעָמִים", "שֶׁאָדָם", "מַשִּׂיא", "אֶת", "בִּתּוֹ", "וְנוֹטֵל", "עָלֶיהָ", "מָעוֹת."]) ∧
    (outlay1073 n true ≠ outlay1073 n false ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [outlay1073] <;> omega

theorem consequence (e n : Nat) :
    ((words.drop 17).take 16 = ["שֶׁפְּעָמִים", "שֶׁאָדָם", "מַשִּׂיא", "אֶת", "בִּתּוֹ", "וְנוֹתֵן", "עָלֶיהָ", "מָעוֹת.", "וּפְעָמִים", "שֶׁאָדָם", "מַשִּׂיא", "אֶת", "בִּתּוֹ", "וְנוֹטֵל", "עָלֶיהָ", "מָעוֹת."]) ∧
    (n ≤ e → after1073 e n false = after1073 e n true + 2*n) := by
  refine ⟨by decide, ?_⟩
  simp [after1073] <;> omega

end Talmud.GivingAndReceivingAtADaughtersMarriage
