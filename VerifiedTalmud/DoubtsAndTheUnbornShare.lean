import VerifiedTalmud.Catalog
/-! 7:3:5. For existing daughters and no sons, count the heirs who share the estate equally in each alternative. A single heir takes everything. The count follows the two descriptions as printed. It does not generalize the handling of uncertainty beyond these cases. -/
namespace Talmud.DoubtsAndTheUnbornShare
open Catalog

def words : List String := ["הָיוּ", "שָָׁם", "זְכָרִים", "מַאֲכִילָן.", "נְקֵיבוֹת", "אֵין", "מַאֲכִילוֹת.", "הָיוּ", "שָָׁם", "זְכָרִים", "מַאֲכִילָן.", "שֶׁהוּא", "סָפֵק", "אֶחָד.", "סָפֵק", "זָכָר", "סָפֵק", "נְקֵבָה.", "וְסָפֵק", "מִדְּבַר", "תּוֹרָה", "לְהַחֲמִיר.", "נְקֵיבוֹת", "אֵינָן", "מַאֲכִילוֹת.", "שֶׁהֵן", "שְׁנֵי", "סְפֵיקוֹת.", "סָפֵק", "זָכָר", "סָפֵק", "נְקֵיבָה.", "מִשֶׁנִּתְאָרְסָה", "סָפֵק", "עַד", "שֶׁלֹּא", "נִתְאָרְסָה.", "וְסָפֵק", "דִּבְרֵיהֶן", "לְהָקֵל.", "מַה", "נַפְשֵׁךְ.", "זָכָר", "הוּא", "כוּלָּהּ", "דִּידֵיהּ.", "נְקֵיבָה", "הִיא", "נָסְבָה", "חוּלְקָהּ", "עִימְּהֹן."]

abbrev share1847 (male : Bool) (daughters : Nat) := if male then 1 else daughters + 1
abbrev uncertainties1847 (sons : Bool) := if sons then 1 else 2

theorem textualCase (n : Nat) :
    ((words.drop 42).take 9 = ["זָכָר", "הוּא", "כוּלָּהּ", "דִּידֵיהּ.", "נְקֵיבָה", "הִיא", "נָסְבָה", "חוּלְקָהּ", "עִימְּהֹן."]) ∧
    (1 ≤ share1847 true n ∧ 1 ≤ share1847 false n ∧ (share1847 true n = share1847 false n ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [share1847]

theorem consequence (a b : Bool) :
    ((words.drop 11).take 3 = ["שֶׁהוּא", "סָפֵק", "אֶחָד."] ∧
     (words.drop 25).take 3 = ["שֶׁהֵן", "שְׁנֵי", "סְפֵיקוֹת."]) ∧
    (uncertainties1847 a = uncertainties1847 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DoubtsAndTheUnbornShare
