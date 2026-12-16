import VerifiedTalmud.Catalog
/-! 2:3:7. An independent objection prevents combination for either purity status. Opposite purity statuses count as an objection. With other conditions fixed the house can combine only matching statuses. -/
namespace Talmud.ObjectionToCombiningDoughs
open Catalog

def words : List String := ["וְאֵין", "הַבַּיִת", "מִצְטָרֵף.", "דָּבָר", "שֶׁהוּא", "מַקְפִּיד", "עַל", "תַּעֲרוּבָתוֹ", "אֵין", "הַבַּיִת", "מִצְטָרֵף", "וּשֶׁאֵין", "מַקְפִּיד", "עַל", "תַּעֲרוּבָתוֹ", "הַבַּיִת", "מִצְטָרֵף.", "עִיסָּה", "טְמֵיאָה", "עִיסָּה", "טְהוֹרָה", "עָשׂוּ", "כְדָבָר", "שֶׁהוּא", "מַקְפִּיד", "עַל", "תַּעֲרוּבָתוֹ."]

abbrev combine366 (objects pureA pureB : Bool) := !(objects || (pureA != pureB))

theorem textualCase (a b : Bool) :
    ((words.drop 3).take 8 = ["דָּבָר", "שֶׁהוּא", "מַקְפִּיד", "עַל", "תַּעֲרוּבָתוֹ", "אֵין", "הַבַּיִת", "מִצְטָרֵף"]) ∧
    (combine366 true a b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 17).take 10 = ["עִיסָּה", "טְמֵיאָה", "עִיסָּה", "טְהוֹרָה", "עָשׂוּ", "כְדָבָר", "שֶׁהוּא", "מַקְפִּיד", "עַל", "תַּעֲרוּבָתוֹ."]) ∧
    (combine366 false a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ObjectionToCombiningDoughs
