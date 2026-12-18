import VerifiedTalmud.Catalog
/-! 6:2:4. In the opening formulation the Hebrew makes an Israelite the landowner in the second case. The aligned English repeats Cohen there. Follow the Hebrew and take mine from the tenant’s perspective. The closing reading keeps the tenant’s own part and divides the owner’s part. Test that particular arrangement under ordinary and exceptional contracts. -/
namespace Talmud.TithesInTheSharecroppingContract
open Catalog

def words : List String := ["יִשְׂרָאֵל", "שֶׁקִּיבֵּל", "שָׂדֶה", "מִכֹּהֵן", "אָמַר", "לוֹ", "עַל", "מְנָת", "שֶׁיְּהוּ", "הַמַּעְשְׂרוֹת", "שֶׁלִּי", "אוֹ", "שֶׁלָּךְ", "אוֹ", "שֶׁלִּי", "וְשֶׁלָּךְ", "מוּתָּר.", "כֹּהֵן", "שֶׁקִּיבֵּל", "שָׂדֶה", "מִיִּשְׂרָאֵל", "אָמַר", "לוֹ", "עַל", "מְנָת", "שֶׁיְּהוּ", "הַמַּעְשְׂרוֹת", "שֶׁלִּי", "מוּתָּר.", "שֶׁלָּךְ", "אָסוּר.", "שֶׁלִּי", "וְשֶׁלָּךְ", "אָסוּר.", "קִיבְּלָהּ", "מִמֶּנּוּ", "כֶּדֶּרֶךְ", "הַמְּקַבְּלִין", "מוּתָּר", "וְאִם", "לָאו", "אָסוּר.", "בְּלֹא", "כַךְ", "אֵין", "הַמַּעְשְׂרוֹת", "שֶׁלָּהֶן.", "אֶלָּא", "הָכֵנִי", "שֶׁלִּי", "שֶׁלִּי", "שֶׁלָּךְ", "שֶׁלִּי", "וְשֶׁלָּךְ", "אִם", "קִיבְּלָהּ", "מִמֶּנּוּ", "כֶּדֶּרֶךְ", "הַמְּקַבְּלִין", "מוּתָּר", "וְאִם", "לָאו", "אָסוּר."]

inductive Terms1782 where | mine | yours | shared deriving DecidableEq
abbrev initial1782 (priestTenant : Bool) (terms : Terms1782) := !priestTenant || decide (terms = .mine)
abbrev revised1782 (ordinary : Bool) := ordinary

theorem textualCase (t : Terms1782) :
    ((words.drop 0).take 4 = ["יִשְׂרָאֵל", "שֶׁקִּיבֵּל", "שָׂדֶה", "מִכֹּהֵן"] ∧
     (words.drop 17).take 4 = ["כֹּהֵן", "שֶׁקִּיבֵּל", "שָׂדֶה", "מִיִּשְׂרָאֵל"] ∧
     (words.drop 29).take 5 = ["שֶׁלָּךְ", "אָסוּר.", "שֶׁלִּי", "וְשֶׁלָּךְ", "אָסוּר."]) ∧
    (initial1782 false t ≠ initial1782 true t ↔ t = .yours ∨ t = .shared) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (ordinary : Bool) :
    ((words.drop 49).take 14 = ["שֶׁלִּי", "שֶׁלִּי", "שֶׁלָּךְ", "שֶׁלִּי", "וְשֶׁלָּךְ", "אִם", "קִיבְּלָהּ", "מִמֶּנּוּ", "כֶּדֶּרֶךְ", "הַמְּקַבְּלִין", "מוּתָּר", "וְאִם", "לָאו", "אָסוּר."]) ∧
    (revised1782 ordinary ≠ initial1782 true .shared ↔ ordinary = true) := by
  refine ⟨by decide, ?_⟩
  cases ordinary <;> decide

end Talmud.TithesInTheSharecroppingContract
