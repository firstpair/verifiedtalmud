import VerifiedTalmud.Catalog
/-! 3:3:1. Read one and two hundred as one affected dish among two hundred others. This counts comparable units. Count one affected loaf with the others. The two mixture clauses use the same measure. -/
namespace Talmud.TheDishAndTheLoafInOrlah
open Catalog

def words : List String := ["משנה:", "תַּבְשִׁיל", "שֶּׁבִּישְּׁלוֹ", "בִקְלִיפֵּי", "עָרְלָה", "יִדָּלֵק.", "נִתְעָרֵב", "בַּאֲחֵרִים", "יַעֲלֶה", "בְאֶחַד", "וּמָאתַיִם.", "תַּנּוּר", "שֶׁהִסִּיקוֹ", "בִקְלִיפֵּי", "עָרְלָה", "וְאָפָה", "בוֹ", "אֶת", "הַפַּת", "תִּידָּלֵק", "הַפַּת.", "נִתְעָרְבָה", "בַּאֲחֵרוֹת", "תַּעֲלֶה", "בְאֶחַד", "וּמָאתַיִם."]

abbrev enough (others : Nat) := 200 ≤ others
abbrev total (others : Nat) := others + 1

theorem textualCase  :
    ((words.drop 1).take 5 = ["תַּבְשִׁיל", "שֶּׁבִּישְּׁלוֹ", "בִקְלִיפֵּי", "עָרְלָה", "יִדָּלֵק."] ∧
     (words.drop 6).take 5 = ["נִתְעָרֵב", "בַּאֲחֵרִים", "יַעֲלֶה", "בְאֶחַד", "וּמָאתַיִם."]) ∧
    (¬ enough 199 ∧ enough 200) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 21).take 5 = ["נִתְעָרְבָה", "בַּאֲחֵרוֹת", "תַּעֲלֶה", "בְאֶחַד", "וּמָאתַיִם."]) ∧
    (enough n ↔ 201 ≤ total n) := by
  refine ⟨by decide, ?_⟩
  unfold enough total; omega

end Talmud.TheDishAndTheLoafInOrlah
