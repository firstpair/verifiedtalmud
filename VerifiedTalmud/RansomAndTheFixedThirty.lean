import VerifiedTalmud.Catalog
/-! 4:5:1. In the first fatal case the coordinates are the owner’s ransom obligation and the judgment on the ox. The distinction in the former leaves the latter unchanged, including for a son or daughter. In the separate case of an enslaved victim the text fixes the amount for male and female alike. Valuations are parameters and need no currency conversion. -/
namespace Talmud.RansomAndTheFixedThirty
open Catalog

def words : List String := ["משנה:", "שׁוֹר", "שֶׁנָּגַח", "אֶת", "הָאָדָם", "וָמֵת", "מוּעָד", "מְשַׁלֵּם", "אֶת", "הַכּוֹפֶר", "וְתָם", "פָּטוּר", "מִן", "הַכּוֹפֶר", "וְזֶה", "וָזֶה", "חַיָיבִין", "מִיתָה", "וְכֵן", "בַּבֵּן", "וְכֵן", "בַּבַּת.", "נָגַח", "עֶבֶד", "אוֹ", "אָמָה", "נוֹתֵן", "שְׁלֹשִׁים", "סְלָעִים", "בֵּין", "שֶׁהוּא", "יָפֶה", "מְנָא", "וּבֵין", "שֶׁאֵינוֹ", "יָפֶה", "אֶלָּא", "דֵינָר", "זָהָב."]

abbrev outcome1004 (warned : Bool) := (warned, true)
abbrev fixed1004 (_female : Bool) (_valuation : Nat) : Nat := 30

theorem textualCase (a b : Bool) :
    ((words.drop 6).take 16 = ["מוּעָד", "מְשַׁלֵּם", "אֶת", "הַכּוֹפֶר", "וְתָם", "פָּטוּר", "מִן", "הַכּוֹפֶר", "וְזֶה", "וָזֶה", "חַיָיבִין", "מִיתָה", "וְכֵן", "בַּבֵּן", "וְכֵן", "בַּבַּת."]) ∧
    ((outcome1004 a).2 = (outcome1004 b).2 ∧ ((outcome1004 a).1 ≠ (outcome1004 b).1 ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (x y : Nat) :
    ((words.drop 22).take 17 = ["נָגַח", "עֶבֶד", "אוֹ", "אָמָה", "נוֹתֵן", "שְׁלֹשִׁים", "סְלָעִים", "בֵּין", "שֶׁהוּא", "יָפֶה", "מְנָא", "וּבֵין", "שֶׁאֵינוֹ", "יָפֶה", "אֶלָּא", "דֵינָר", "זָהָב."]) ∧
    (fixed1004 false x = 30 ∧ fixed1004 true y = fixed1004 false x) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, rfl⟩

end Talmud.RansomAndTheFixedThirty
