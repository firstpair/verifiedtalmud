import VerifiedTalmud.Catalog
/-! 7:4:4. The first flag marks the owners’ being sunk in loss; the second marks their despair. Rebbi Aḥa, who gives this distinction, is not named because the catalog has no separate Jerusalem Talmud entry for him. The first flag marks land rather than movables; the second selects Rebbi La, who holds that despair applies to land although land cannot be stolen. -/
namespace Talmud.SubmergedFieldAndDespair
open Catalog

def words : List String := ["מֵאֵימָתַי", "נִקְרָא", "אַנָּס", "מִשֶּׁיִּשְׁקַע.", "אָמַר", "רִבִּי", "אָחָא", "נִשְׁתַּקְעוּ", "הַבְּעָלִים", "וְלֹא", "נִתְיָיאֲשׁוּ", "הַבְּעָלִים", "אִיסּוּרוֹ", "דְּבַר", "תּוֹרָה.", "נִתְיָיאֲשׁוּ", "הַבְּעָלִים", "וְלֹא", "נִשְׁתַּקְעוּ", "הַבְּעָלִים", "אִיסּוּרָן", "מִדִּבְרֵיהֶן.", "וְיֵשׁ", "קַרְקַע", "נִגְזָל.", "אָמַר", "רִבִּי", "לָא", "אַף", "עַל", "פִּי", "שֶׁאֵין", "קַרְקַע", "נִגְזָל", "יֵשׁ", "יֵיאוּשׁ", "לְקַרְקַע."]

abbrev torahLevel (submerged despaired : Bool) : Bool := submerged && !despaired
abbrev canDespair (isLand rebbiLa : Bool) : Bool := !isLand || rebbiLa

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 26).take 2 = ["רִבִּי", "לָא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 9).take 5 = ["וְלֹא", "נִתְיָיאֲשׁוּ", "הַבְּעָלִים", "אִיסּוּרוֹ", "דְּבַר"]) ∧
    (torahLevel true false = true ∧ torahLevel false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 33).take 3 = ["נִגְזָל", "יֵשׁ", "יֵיאוּשׁ"]) ∧
    (canDespair true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SubmergedFieldAndDespair
