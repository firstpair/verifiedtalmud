import VerifiedTalmud.Catalog
/-! 10:11:4. On a numbered interval, a displacement of d stays within the original wound in both directions exactly when d does not exceed the smaller margin. Require that the lower coordinate does not underflow. For a slide in one direction between two allowed endpoints every intermediate position is also in the wound. Checking endpoints alone would not suffice for a path that reverses direction. -/
namespace Talmud.YaakovAndTheMovingDressing
open Catalog

def words : List String := ["תַּנֵּי.", "רְטִיָיה", "שֶׁתָּפְחָה", "מַחֲזִירין", "אוֹתָהּ", "בַּשַּׁבָּת.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יָסָא.", "וְהִיא", "שֶׁתָּפְחָה", "כְּנֶגֶד", "הַמַּכָּה.", "וְהָתַנֵּי.", "הֶחֱלִיקָה", "מִלְּמַטָּן", "מַחֲזִירָהּ", "מִלְּמַעֲלָן.", "הֶחֱלִיקָה", "מִלְּמַעֲלָן", "מַחֲזִירָהּ", "מִלְּמַטָּן.", "וּבִלְבַד", "שֶׁלֹּא", "תֵצֵא", "רְשׁוּת", "כָּל", "אוֹתָהּ", "הַמַּכָּה.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בָּשֵׁם", "רִבִּי", "יָסָא.", "מַכָּה", "שֶׁנִּתְרַפָּאת", "נוֹתְנִין", "עָלֶיהָ", "רְטִיָיה.", "שֶׁאֵינוֹ", "אֶלָּא", "כִּמְשָׁמֵרָה.", "רִבִּי", "בּוּן", "בְּשֵׁם", "רַבָּנִן", "דְּתַמָּן.", "נוֹתְנִין", "רְטִיָיה", "עַל", "גַּבֵּי", "מַכָּה", "בַשַּׁבָּת", "שֶׁאֵינוֹ", "אֶלָּא", "כִּמְשָׁמֵרָה.", "אָמַר", "רִבִּי", "תַנְחוּמָא.", "חוץ", "מֵעָלֵי", "גְפָנִים", "שֶׁהֵן", "לִרְפוּאָה."]

def within (a b x : Nat) := a ≤ x ∧ x ≤ b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 6).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  false

theorem textualCase (a b d x : Nat) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 18).take 4 = ["הֶחֱלִיקָה", "מִלְּמַטָּן", "מַחֲזִירָהּ", "מִלְּמַעֲלָן."] ∧
     (words.drop 22).take 4 = ["הֶחֱלִיקָה", "מִלְּמַעֲלָן", "מַחֲזִירָהּ", "מִלְּמַטָּן."] ∧
     (words.drop 26).take 7 = ["וּבִלְבַד", "שֶׁלֹּא", "תֵצֵא", "רְשׁוּת", "כָּל", "אוֹתָהּ", "הַמַּכָּה."]) ∧
    (within a b x → ((d ≤ x ∧ within a b (x-d) ∧ within a b (x+d)) ↔ d ≤ min (x-a) (b-x))) := by
  refine ⟨by decide, ?_⟩
  unfold within
  omega

theorem consequence (a b x y z : Nat) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 26).take 7 = ["וּבִלְבַד", "שֶׁלֹּא", "תֵצֵא", "רְשׁוּת", "כָּל", "אוֹתָהּ", "הַמַּכָּה."] ∧
     (words.drop 22).take 4 = ["הֶחֱלִיקָה", "מִלְּמַעֲלָן", "מַחֲזִירָהּ", "מִלְּמַטָּן."]) ∧
    (within a b x → within a b y → x ≤ z → z ≤ y → within a b z) := by
  refine ⟨by decide, ?_⟩
  unfold within
  omega

end Talmud.YaakovAndTheMovingDressing
