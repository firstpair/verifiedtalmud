import VerifiedTalmud.Catalog
/-! 2:1:8. Items are ranked: fig cake 1, all one body; bunch 2, one grip but not one body; heap 3, neither. Had only the fig cake been stated, one would infer heave only for items like it, not for the bunch. Had only the bunch been stated one would exclude the heap, which is not held in one grip; stating the heap covers all three. -/
namespace Talmud.FigCakeBunchAndHeap
open Catalog

def words : List String := ["וְלִיתְנֵי", "עִיגּוּל", "וְלָא", "לִיתְנֵי", "אֲגוּדָה", "וְנִיתְנֵי", "אֲגוּדָה", "וְלָא", "לִיתְנֵי", "עֲרֵימָה.", "אִילּוּ", "תַנִּינָן", "עִיגּוּל", "וְלָא", "תַנִּינָן", "אֲגוּדָה", "הֲוֵינָן", "אָמְרִין", "עִיגּוּל", "שֶׁכּוּלּוֹ", "גוּף", "אֶחָד", "תּוֹרֵם.", "אֲגוּדָה", "שֶׁאֵין", "כּוּלָּהּ", "גוּף", "אֶחָד", "אֵינוֹ", "תּוֹרֵם.", "הֲוֵי", "צוֹרְכָה", "מִיתְנֵי", "אֲגוּדָה.", "וְאִילּוּ", "תַנִּינָן", "אֲגוּדָה", "וְלָא", "תַנִּינָן", "עֲרֵימָה", "הֲוִינָן", "אָמְרִין", "אֲגוּדָה", "שֶׁכּוּלָּהּ", "תְּפוּשָׂה", "אַחַת", "תּוֹרֵם", "עֲרֵימָה", "שֶׁאֵין", "כּוּלָּהּ", "תְּפוּשָׂה", "אַחַת", "אֵינוֹ", "תוֹרֵם.", "הֲוֵי", "צוֹרְכָא", "מִיתְנֵי", "עִיגּוּל", "וְצוֹרְכָא", "נִיתְנֵי", "אֲגוּדָה", "וְצוֹרְכָא", "מִיתְנֵי", "עֲרֵימָה."]

abbrev inferredAllowed (stated item : Nat) : Bool := decide (item ≤ stated)

theorem textualCase  :
    ((words.drop 10).take 6 = ["אִילּוּ", "תַנִּינָן", "עִיגּוּל", "וְלָא", "תַנִּינָן", "אֲגוּדָה"]) ∧
    (inferredAllowed 1 1 = true ∧ inferredAllowed 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 6 = ["וְאִילּוּ", "תַנִּינָן", "אֲגוּדָה", "וְלָא", "תַנִּינָן", "עֲרֵימָה"]) ∧
    (inferredAllowed 2 3 = false ∧ inferredAllowed 3 1 = true ∧ inferredAllowed 3 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FigCakeBunchAndHeap
