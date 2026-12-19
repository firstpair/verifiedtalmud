import VerifiedTalmud.Catalog
/-! 5:8:4. Formalize only the rabbis’ premise that the available interval fell short of the time presumed necessary. For any such interval a shorter one is also insufficient. No biological threshold is asserted. The stated reason alone ceases to apply once the shortfall is made up. This is an analysis of the text’s inference and supplies no test of water safety. -/
namespace Talmud.TheCisternAndTheTimeOfPursuit
open Catalog

def words : List String := ["חִיוְיָא", "מִי", "פֲרֵי", "בַתְרֵיהּ", "נְפַל", "לְגוֹבָא.", "אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רַבָּנִין", "וְאַכְשְׁרוּן.", "אָמְרִין.", "אֵין", "פְּנַאי", "לְהַטִּיל", "אֵירֶס."]

def insufficient (elapsed required : Nat) := elapsed < required

theorem textualCase (s t r : Nat) :
    ((words.drop 0).take 6 = ["חִיוְיָא", "מִי", "פֲרֵי", "בַתְרֵיהּ", "נְפַל", "לְגוֹבָא."] ∧
     (words.drop 6).take 5 = ["אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רַבָּנִין", "וְאַכְשְׁרוּן."]) ∧
    (insufficient t r → s ≤ t → insufficient s r) := by
  refine ⟨by decide, ?_⟩
  unfold insufficient; omega

theorem consequence (t r d : Nat) :
    ((words.drop 12).take 4 = ["אֵין", "פְּנַאי", "לְהַטִּיל", "אֵירֶס."]) ∧
    (insufficient t r → (¬ insufficient (t+d) r ↔ r-t ≤ d)) := by
  refine ⟨by decide, ?_⟩
  unfold insufficient; omega

end Talmud.TheCisternAndTheTimeOfPursuit
