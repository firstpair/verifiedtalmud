import VerifiedTalmud.Catalog
/-! 6:1:1. Amounts are in perutot, taking a silver ma’ah as 32 perutot, so two silver are 64. The oath requires the denied part to reach two silver; here 63 are denied. With the same units the claim is 65 perutot; admitting one peruta leaves two full silver coins denied, so the oath applies. -/
namespace Talmud.TwoSilverCoinsAndAPeruta
open Catalog

def words : List String := ["משנה:", "שְׁבוּעַת", "הַדַּיָינִין", "הַטַּעֲנָה", "שְׁתֵּי", "כֶסֶף", "וְהַהוֹדָיָיה", "בְּשָׁוֶה", "פְרוּטָה.", "וְאִם", "אֵין", "הַהוֹדָיָיה", "מִמִּין", "הַטַּעֲנָה", "פָּטוּר.", "כֵּיצַד", "שְׁתֵּי", "כֶסֶף", "לִי", "בְיָדֶךָ", "אֵין", "לְךָ", "בְיָדִי", "אֶלָּא", "פְרוּטָה", "פָּטוּר.", "שְׁתֵּי", "כֶסֶף", "ופְרוּטָה", "לִי", "בְיָדֶךָ", "אֵין", "לְךָ", "בְיָדִי", "אֶלָּא", "פְרוּטָה", "חַיָיב.", "מְנָה", "לִי", "בְיָדֶךָ", "אֵין", "לְךָ", "בְיָדִי", "פָּטוּר.", "מְנָה", "לִי", "בְיָדֶךָ", "אֵין", "לְךָ", "בְיָדִי", "אֶלָּא", "חֲמִשִּׁים", "דֵּינָר", "חַיָיב.", "מְנָה", "לְאַבָּא", "בְיָדֶךָ", "אֵין", "לְךָ", "בְיָדִי", "אֶלָּא", "חֲמִשִּׁים", "פָּטוּר", "מִפְּנֵי", "שֶׁהוּא", "כְמֵשִׁיב", "אֲבֵדָה:"]

abbrev twoSilver : Nat := 64
abbrev judgesOath (claimed admitted : Nat) : Prop := 1 ≤ admitted ∧ twoSilver ≤ claimed - admitted

theorem textualCase (k : Nat) :
    ((words.drop 16).take 8 = ["שְׁתֵּי", "כֶסֶף", "לִי", "בְיָדֶךָ", "אֵין", "לְךָ", "בְיָדִי", "אֶלָּא"]) ∧
    (k = 1 → ¬ judgesOath twoSilver k) := by
  refine ⟨by decide, ?_⟩
  unfold judgesOath twoSilver
  omega

theorem consequence (k : Nat) :
    ((words.drop 26).take 10 = ["שְׁתֵּי", "כֶסֶף", "ופְרוּטָה", "לִי", "בְיָדֶךָ", "אֵין", "לְךָ", "בְיָדִי", "אֶלָּא", "פְרוּטָה"]) ∧
    (k = 1 → judgesOath (twoSilver + 1) k) := by
  refine ⟨by decide, ?_⟩
  unfold judgesOath twoSilver
  omega

end Talmud.TwoSilverCoinsAndAPeruta
