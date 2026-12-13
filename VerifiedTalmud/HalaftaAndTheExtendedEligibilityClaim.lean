import VerifiedTalmud.Catalog
/-! 1:3:4. Distinguish ordinary priestly eligibility from the added high-priest case. The ordinary claim can hold while the extended claim fails exactly when only the ordinary condition is satisfied. In the two-condition model the ordinary ruling leaves both answers open for the special case. The additional teaching selects the affirmative extension. -/
namespace Talmud.HalaftaAndTheExtendedEligibilityClaim
open Catalog

def words : List String := ["מַה", "פְלִיגִין.", "בְּתוּלָה", "הַנִּבְעֶלֶת", "מִן", "הַקָּטָן", "וּמִמִּי", "שֶׁאֵינוֹ", "אִישׁ", "כְּשֵׁירָה", "לִכְהוּנָה.", "תַּנֵּי", "רִבִּי", "חֲלַפְתָּא", "בַּר", "שָׁאוּל.", "כְּשֵׁירָה", "אֲפִילוּ", "לְכֹהֵן", "גָּדוֹל."]

def stronger (general special : Bool) := general && special

def inPassage (p : Person) : Bool :=
  if p = «rebbi-halaphta-b-shal» then decide ((words.drop 12).take 4 = ["רִבִּי", "חֲלַפְתָּא", "בַּר", "שָׁאוּל."]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rebbi-halaphta-b-shal» = true ∧
     (words.drop 9).take 2 = ["כְּשֵׁירָה", "לִכְהוּנָה."] ∧
     (words.drop 11).take 5 = ["תַּנֵּי", "רִבִּי", "חֲלַפְתָּא", "בַּר", "שָׁאוּל."] ∧
     (words.drop 16).take 4 = ["כְּשֵׁירָה", "אֲפִילוּ", "לְכֹהֵן", "גָּדוֹל."]) ∧
    ((g = true ∧ stronger g s = false) ↔ g = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence  :
    (inPassage «rebbi-halaphta-b-shal» = true ∧
     (words.drop 9).take 2 = ["כְּשֵׁירָה", "לִכְהוּנָה."] ∧
     (words.drop 17).take 3 = ["אֲפִילוּ", "לְכֹהֵן", "גָּדוֹל."]) ∧
    (¬ ∃ f : Bool → Bool, ∀ g s, f g = stronger g s) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h true true).symm.trans (h true false); contradiction

end Talmud.HalaftaAndTheExtendedEligibilityClaim
