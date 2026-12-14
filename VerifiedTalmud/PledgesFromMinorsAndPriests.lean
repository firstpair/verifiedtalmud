import VerifiedTalmud.Catalog
/-! 1:3:2–3. The flags record that he grew two pubic hairs and that he is a Cohen. No pledges are taken from Cohanim, out of respect, whatever their age. -/
namespace Talmud.PledgesFromMinorsAndPriests
open Catalog

def paragraph2 : List String := ["הלכה:", "בַּחֲמִשָּׁה", "עָשָׂר", "בּוֹ", "כול׳.", "הָא", "לִתְבּוֹעַ", "תּוֹבְעִין.", "הָדָא", "דְתֵימַר", "בְּשֶׁהֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת.", "אֲבָל", "אִם", "לֹא", "הֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת", "לְֹא", "בְדָא.", "וּלְמַשְׁכֵּן", "אֵין", "מְמַשְׁכְּנִין", "עַד", "שֶׁיָּבִיא", "שְׁתֵּי", "שְׂעָרוֹת."]
def paragraph3 : List String := ["כֵּינִי", "מַתְנִיתָא.", "אֵין", "מְמַשְׁכְּנִין", "אֶת", "הַכֹּהֲנִים", "מִפְּנֵי", "דֶּרֶךְ", "הַכָּבוֹד."]

def words : List String := paragraph2 ++ paragraph3
abbrev mayPledge (twoHairs priest : Bool) := twoHairs && !priest

theorem textualCase (h : Bool) :
    ((words.drop 21).take 7 = ["וּלְמַשְׁכֵּן", "אֵין", "מְמַשְׁכְּנִין", "עַד", "שֶׁיָּבִיא", "שְׁתֵּי", "שְׂעָרוֹת."]) ∧
    (mayPledge h false = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 30).take 7 = ["אֵין", "מְמַשְׁכְּנִין", "אֶת", "הַכֹּהֲנִים", "מִפְּנֵי", "דֶּרֶךְ", "הַכָּבוֹד."]) ∧
    (mayPledge h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PledgesFromMinorsAndPriests
