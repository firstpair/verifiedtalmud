import VerifiedTalmud.Catalog
/-! 2:1:15. Track participation only. Both readings count one or two fingers and neither counts a participant once the lottery is cancelled. Include zero as no entry. Reaching four cancels the lottery in the text. Test simultaneous change, in either direction. -/
namespace Talmud.CountingTheThirdFinger
open Catalog

def words : List String := ["מַהוּ", "הַצְבִּיעוּ.", "הוּצִיאוּ", "אֶצְבַּע.", "הוֹצִיאוּ", "אַחַת", "מוֹנִין", "לוֹ.", "שְׁתַּיִם", "מוֹנִין", "לֹו.", "שָׁלשׁ", "אֵין", "מוֹנִין", "לוֹ.", "מָהוּ", "אֵין", "מוֹנִין.", "כָּל", "עִיקָּר.", "אֵין", "מוֹנִין", "לוֹ", "אֶת", "הַיְּתֵירָה.", "אַרְבַּע", "הַמְמוּנֶה", "מַכֶּה", "אוֹתוֹ", "בַפַקִּיעַ", "וּבָטֵל", "הַפַּיִיס."]

abbrev present1859 (n : Nat) := 1 ≤ n ∧ n ≤ 3
abbrev strict1859 (n : Nat) := 1 ≤ n ∧ n ≤ 2

theorem textualCase (n : Nat) :
    ((words.drop 11).take 14 = ["שָׁלשׁ", "אֵין", "מוֹנִין", "לוֹ.", "מָהוּ", "אֵין", "מוֹנִין.", "כָּל", "עִיקָּר.", "אֵין", "מוֹנִין", "לוֹ", "אֶת", "הַיְּתֵירָה."]) ∧
    ((present1859 n ∧ ¬ strict1859 n) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold present1859 strict1859
  omega

theorem consequence (n : Nat) :
    ((words.drop 4).take 7 = ["הוֹצִיאוּ", "אַחַת", "מוֹנִין", "לוֹ.", "שְׁתַּיִם", "מוֹנִין", "לֹו."] ∧
     (words.drop 30).take 2 = ["וּבָטֵל", "הַפַּיִיס."]) ∧
    (((¬ (present1859 n ↔ present1859 (n+1))) ∧ ¬ (strict1859 n ↔ strict1859 (n+1))) ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold present1859 strict1859
  omega

end Talmud.CountingTheThirdFinger
