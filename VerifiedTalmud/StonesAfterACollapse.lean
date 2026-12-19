import VerifiedTalmud.Catalog
/-! 10:1:1, 10:1:2. For stones of equal accounting value and a recognized amount within the share, returning those stones reduces the balance still to be allotted by precisely their number. Contrast only the two signs in the baraita. The oven-like case points to the upper stones and an outward fall points to the lower ones. These are indications for division, not a general physical law. -/
namespace Talmud.StonesAfterACollapse
open Catalog

def paragraph1 : List String := ["משנה:", "הַבַּיִת", "וְהָעֲלִיָיה", "שֶׁל", "שְׁנַיִם", "שֶׁנָּפְלוּ", "שְׁנֵיהֶן", "חוֹלְקִין", "בָּעֵצִים", "וּבָאֲבָנִים", "וּבֶעָפָר.", "רוֹאִין", "אֵילּוּ", "אֲבָנִים", "הָרְאוּיוֹת", "לְהִשְׁתַּבֵּר.", "הָיָה", "אֶחָד", "מֵהֶן", "מַכִּיר", "מִקְצָת", "אֲבָנָיו", "נוֹטְלָן", "וְעוֹלוֹת", "לוֹ", "מִן", "הַחֶשְׁבּוֹן."]
def paragraph2 : List String := ["הלכה:", "הַבַּיִת", "וְהָעֲלִיָיה", "שֶׁלִּשְׁנַיִם", "שֶׁנָּפְלוּ", "כול׳.", "תַּנֵּי.", "נִכְמַר", "כְּתַנּוּר", "הָעֶלְיוֹנוֹת", "רְאוּיוֹת", "לִישָּׁבֵר.", "נָפַל", "לְחוּץ", "הַתַּחְתּוֹנוֹת", "רְאוּיוֹת", "לִישָּׁבֵר."]

def words : List String := paragraph1 ++ paragraph2
def rest (share identified : Nat) := share - identified
def likelyUpper (outward : Bool) := !outward

theorem credit (recognized share : Nat) :
    ((words.drop 22).take 5 = ["נוֹטְלָן", "וְעוֹלוֹת", "לוֹ", "מִן", "הַחֶשְׁבּוֹן."]) ∧
    (recognized ≤ share → recognized + rest share recognized = share) := by
  refine ⟨by decide, ?_⟩
  unfold rest
  omega

theorem breakage (outward : Bool) :
    ((words.drop 36).take 3 = ["הָעֶלְיוֹנוֹת", "רְאוּיוֹת", "לִישָּׁבֵר."] ∧
     (words.drop 41).take 3 = ["הַתַּחְתּוֹנוֹת", "רְאוּיוֹת", "לִישָּׁבֵר."]) ∧
    (likelyUpper outward ≠ likelyUpper (!outward) ∧ likelyUpper true = false) := by
  refine ⟨by decide, ?_⟩
  cases outward <;> decide

end Talmud.StonesAfterACollapse
