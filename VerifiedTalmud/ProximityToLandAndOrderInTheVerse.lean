import VerifiedTalmud.Catalog
/-! 6:4:5. Use distance from the governing occurrence of land as the primary key. At equal distance the earlier position in the verse wins. For a later item to displace an earlier one it must be closer to land. The comparison is between items of the seven kinds. -/
namespace Talmud.ProximityToLandAndOrderInTheVerse
open Catalog

def words : List String := ["הָיוּ", "לְפָנָיו", "מִינִין", "שִׁבְעָה", "עַל", "אֵי", "זֶה", "מֵהֶן", "הוּא", "מְבָרֵךְ.", "תַּמָּן", "אָמְרִין", "כָּל", "הַקּוֹדֵם", "לְמִקְרָא", "קוֹדֵם", "לִבְרָכָה", "וְכָל", "הַסָּמוּךְ", "לָאָרֶץ", "קוֹדֵם", "לַכֹּל."]

abbrev first1019 (distA posA distB posB : Nat) := distA < distB ∨ (distA = distB ∧ posA < posB)

theorem textualCase (d a b : Nat) :
    ((words.drop 12).take 10 = ["כָּל", "הַקּוֹדֵם", "לְמִקְרָא", "קוֹדֵם", "לִבְרָכָה", "וְכָל", "הַסָּמוּךְ", "לָאָרֶץ", "קוֹדֵם", "לַכֹּל."]) ∧
    (first1019 d a d b ↔ a < b) := by
  refine ⟨by decide, ?_⟩
  unfold first1019
  omega

theorem consequence (a b x y : Nat) :
    ((words.drop 17).take 5 = ["וְכָל", "הַסָּמוּךְ", "לָאָרֶץ", "קוֹדֵם", "לַכֹּל."]) ∧
    (a < b → (first1019 y b x a ↔ y < x)) := by
  refine ⟨by decide, ?_⟩
  unfold first1019
  omega

end Talmud.ProximityToLandAndOrderInTheVerse
