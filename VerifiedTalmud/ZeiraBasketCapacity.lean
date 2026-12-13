import VerifiedTalmud.Catalog
/-! 8:1:3. Applying the treasury basket to Rabbi Zeira’s question, four or five baskets correspond exactly to twelve or fifteen seahs. The lower and upper counts exceed the three treasury baskets by three and six seahs respectively. -/
namespace Talmud.ZeiraBasketCapacity
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "מְפַנִּין", "אַרְבַּע", "וְחָמֵשׁ", "קוּפּוֹת.", "רִבִּי", "זְעוּרָא", "שָׁאַל", "לְרִבִּי", "יֹאשִׁיָּה.", "כַּמָּה", "הוּא", "שִׁיעוּרָהּ", "שֶׁלְּקוּפְּה.", "אָמַר", "לֵיהּ.", "נִלְמוֹד", "סָתוּם", "מִן", "הַמְפוֹרָשׁ.", "דְּתַנִּינָן", "תַּמָּן.", "בְּשָׁלֹשׁ", "קוּפּוֹת", "שֶׁל", "שָׁלֹשׁ", "שָׁלֹשׁ", "סְאִין", "תּוֹרְמִין", "אֶת", "הַלִּשְׁכָּה."]

def volume (baskets : Nat) := 3 * baskets

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 6).take 2 = ["רִבִּי", "זְעוּרָא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 2).take 4 = ["מְפַנִּין", "אַרְבַּע", "וְחָמֵשׁ", "קוּפּוֹת."] ∧
     (words.drop 23).take 9 = ["בְּשָׁלֹשׁ", "קוּפּוֹת", "שֶׁל", "שָׁלֹשׁ", "שָׁלֹשׁ", "סְאִין", "תּוֹרְמִין", "אֶת", "הַלִּשְׁכָּה."]) ∧
    ((n = 4 ∨ n = 5) ↔ (volume n = 12 ∨ volume n = 15)) := by
  refine ⟨by decide, ?_⟩
  unfold volume
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 2).take 4 = ["מְפַנִּין", "אַרְבַּע", "וְחָמֵשׁ", "קוּפּוֹת."] ∧
     (words.drop 23).take 9 = ["בְּשָׁלֹשׁ", "קוּפּוֹת", "שֶׁל", "שָׁלֹשׁ", "שָׁלֹשׁ", "סְאִין", "תּוֹרְמִין", "אֶת", "הַלִּשְׁכָּה."]) ∧
    ((n = 4 ∨ n = 5) → (volume n - volume 3 = 3 ∨ volume n - volume 3 = 6)) := by
  refine ⟨by decide, ?_⟩
  unfold volume
  omega

end Talmud.ZeiraBasketCapacity
