import VerifiedTalmud.Catalog
/-! 2:2:1. Measure inside and outside in a common unit. Even with the head inside, the portion inside must strictly exceed the remainder. The text ties the permission to add distance to adding planks. Model adding as a strict increase in count. For any current count, one more witnesses an increase and no unchanged count does. This does not specify required spacing. -/
namespace Talmud.TheCowAndThePlanksAroundTheWell
open Catalog

def words : List String := ["משנה:", "מוּתָּר", "לְהַקְרִיב", "לַבְּאֵר", "וּבִלְבַד", "שֶׁתְּהֵא", "פָרָה", "רֹאשָׁהּ", "וְרוּבָּהּ", "בִּפְנִים", "וְשׁוֹתָה.", "מוּתָּר", "לְהַרְחִיק", "כָּל", "שֶׁהוּא", "וּבִלְבַד", "שֶׁיַרְבֶּה", "בַפַּסִּים:"]

abbrev majority1043 (inside outside : Nat) := inside + outside < 2 * inside
abbrev near1043 (head : Bool) (inside outside : Nat) := head = true ∧ majority1043 inside outside

theorem textualCase (i o : Nat) :
    ((words.drop 4).take 7 = ["וּבִלְבַד", "שֶׁתְּהֵא", "פָרָה", "רֹאשָׁהּ", "וְרוּבָּהּ", "בִּפְנִים", "וְשׁוֹתָה."]) ∧
    (near1043 true i o ↔ o < i) := by
  refine ⟨by decide, ?_⟩
  simp [near1043, majority1043] <;> omega

theorem consequence (n : Nat) :
    ((words.drop 11).take 7 = ["מוּתָּר", "לְהַרְחִיק", "כָּל", "שֶׁהוּא", "וּבִלְבַד", "שֶׁיַרְבֶּה", "בַפַּסִּים:"]) ∧
    ((∃ next : Nat, n < next) ∧ ¬ n < n) := by
  refine ⟨by decide, ?_⟩
  exact ⟨⟨n+1, by omega⟩, by omega⟩

end Talmud.TheCowAndThePlanksAroundTheWell
