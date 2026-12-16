import VerifiedTalmud.Catalog
/-! 9:1:8. Compare the two proposed times without choosing one. For a strict reversal the loss must exceed the original margin. Start with more impure members. Strictly exceeding their lead leaves a pure majority, with ties outside both reversals. -/
namespace Talmud.WhenThePublicMajorityChanges
open Catalog

def words : List String := ["הָיָה", "הַצִּיבּוּר", "רוּבָּן", "טְהוּרִין", "וּמִיעוּטָן", "טְמֵאִין.", "וּמֵתוּ", "מִן", "הַטְּהוֹרִים", "בֵּין", "שְׁחִיטָה", "לִזְרִיקָה.", "אַחַר", "מִי", "אַתְּ", "מְהַלֵּךְ.", "אַחַר", "שְׁחִיטָה", "[אוֹ]", "אַחַר", "זְרִיקָה.", "אִין", "תֵּימַר.", "אַחַר", "שְׁחִיטָה.", "אֵינָן", "עוֹשִׂין", "בְּטוּמְאָה.", "אִין", "תֵּימַר.", "אַחַר", "זְרִיקָה.", "עוֹשִׂים", "בְּטוּמְאָה.", "הָיָה", "הַצִּיבּוּר", "רוּבָּן", "טְמֵאִין", "וּמִיעוּטָן", "טְהוּרִין.", "וּמֵתוּ", "מִן", "הַטְּמֵאִים", "בֵּין", "שְׁחִיטָה", "לִזְרִיקָה.", "אַחַר", "מִי", "אַתְּ", "מְהַלֵּךְ.", "אַחַר", "שְׁחִיטָה", "אוּ", "אַחַר", "זְרִיקָה.", "אִין", "תֵּימַר.", "אַחַר", "שְׁחִיטָה.", "עוֹשִׂין", "בְּטוּמְאָה.", "אִין", "תֵּימַר.", "אַחַר", "זְרִיקָה.", "אֵינָן", "עוֹשִׂין", "בְּטוּמְאָה."]

abbrev impurity411 (pure impure : Nat) := pure < impure

theorem textualCase (p i d : Nat) :
    ((words.drop 6).take 6 = ["וּמֵתוּ", "מִן", "הַטְּהוֹרִים", "בֵּין", "שְׁחִיטָה", "לִזְרִיקָה."]) ∧
    (i < p → d ≤ p → (impurity411 (p-d) i ↔ p-i < d)) := by
  refine ⟨by decide, ?_⟩
  unfold impurity411
  omega

theorem consequence (p i d : Nat) :
    ((words.drop 40).take 6 = ["וּמֵתוּ", "מִן", "הַטְּמֵאִים", "בֵּין", "שְׁחִיטָה", "לִזְרִיקָה."]) ∧
    (p < i → d ≤ i → (impurity411 p i ∧ i-d < p ↔ i-p < d)) := by
  refine ⟨by decide, ?_⟩
  unfold impurity411
  omega

end Talmud.WhenThePublicMajorityChanges
