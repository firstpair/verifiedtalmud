import VerifiedTalmud.Catalog
/-! 4:7:12. For Rabbi Avin’s comparison, let the affected portion be one litra measured in any positive integral subdivision. The rest outweighs it precisely when the total exceeds two litra. Both vessels meet the test exactly when even the smaller total exceeds two litra. Excess in one cannot make up a shortfall in the other. -/
namespace Talmud.MoreThanTwoLitraInEach
open Catalog

def words : List String := ["דְּרָסָהּ", "וְאֵין", "יָדוּעַ", "אֵיכָן", "דְּרָסָהּ", "דִּבְרֵי", "הַכֹּל", "תַּעֲלֶה.", "אָמַר", "רִבִּי", "אָבִין", "וְצָרִיךְ", "שֶׁיְּהֵא", "בְכָל", "אַחַת", "שְׁנֵי", "לִיטְרִין", "וְכָל", "שֶׁהוּא", "כְּדֵי", "שֶׁתִּיבָּטֵל", "בְּרוֹב."]

def majority (unit total : Nat) := 0 < unit ∧ unit < total-unit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 9).take 2 = ["רִבִּי", "אָבִין"]) else
  false

theorem textualCase (u t : Nat) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 0).take 8 = ["דְּרָסָהּ", "וְאֵין", "יָדוּעַ", "אֵיכָן", "דְּרָסָהּ", "דִּבְרֵי", "הַכֹּל", "תַּעֲלֶה."] ∧
     (words.drop 13).take 9 = ["בְכָל", "אַחַת", "שְׁנֵי", "לִיטְרִין", "וְכָל", "שֶׁהוּא", "כְּדֵי", "שֶׁתִּיבָּטֵל", "בְּרוֹב."]) ∧
    (0 < u → (majority u t ↔ 2*u < t)) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

theorem consequence (u x y : Nat) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 13).take 6 = ["בְכָל", "אַחַת", "שְׁנֵי", "לִיטְרִין", "וְכָל", "שֶׁהוּא"] ∧
     (words.drop 20).take 2 = ["שֶׁתִּיבָּטֵל", "בְּרוֹב."]) ∧
    (0 < u → (majority u x ∧ majority u y ↔ 2*u < min x y)) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

end Talmud.MoreThanTwoLitraInEach
