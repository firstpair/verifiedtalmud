import VerifiedTalmud.Catalog
/-! 1:3:2. Three: one who says “I am impure for you”, “Heaven is between you and me”, or “I am separated from the Jews”. The model counts them. The flags mark following the earlier Mishnah and the matter having likelihood. Rebbi Abin: even under the later Mishnah the woman is forbidden teruma, because the matter has likelihood. -/
namespace Talmud.ThreeWomenWhoCollectTheirKetubah
open Catalog

def words : List String := ["הלכה:", "אֵילּוּ", "אֲסוּרוֹת", "מִלֶּאֱכֹל", "בַּתְּרוּמָה", "כול׳.", "מַתְנִיתִין", "לֹא", "כַמִּשְׁנָה", "הָרִאשׁוֹנָה.", "דְּתַנִינָן", "תַּמָּן.", "בָּרִאשׁוֹנָה", "הָיוּ", "אוֹמְרִים.", "שָׁלֹשׁ", "נָשִׁים", "יוֹצְאוֹת", "וְנוֹטְלוֹת", "כְּתוּבָּה.", "הָאוֹמֶרֶת.", "טְמֵיאָה", "אֲנִי", "לָךְ.", "שָׁמַיִם", "בֵּינִי", "לְבֵינָךְ.", "וּנְטוּלָה", "אֲנִי", "מִן", "הַיְּהוּדִים.", "אָמַר", "רִבִּי", "אָבִין.", "וַאֲפִילוּ", "תֹאמַר", "כַּמִּשְׁנָה", "הָאַחֲרוֹנָה.", "מִכָּל", "מָקוֹם", "יֵשׁ", "רַגְלַיִם", "לְדָבָר."]

abbrev ketubahWomen (impure heaven separated : Nat) : Nat := impure + heaven + separated
abbrev forbiddenTeruma (earlierMishna likelihood : Bool) := earlierMishna || likelihood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 32).take 2 = ["רִבִּי", "אָבִין."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 15).take 5 = ["שָׁלֹשׁ", "נָשִׁים", "יוֹצְאוֹת", "וְנוֹטְלוֹת", "כְּתוּבָּה."]) ∧
    (ketubahWomen 1 1 1 = 3 ∧ ketubahWomen 1 1 n = 2 + n) := by
  refine ⟨by decide, ?_⟩
  unfold ketubahWomen
  omega

theorem consequence (l : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 38).take 5 = ["מִכָּל", "מָקוֹם", "יֵשׁ", "רַגְלַיִם", "לְדָבָר."]) ∧
    (forbiddenTeruma false true = true ∧ forbiddenTeruma true l = true ∧ forbiddenTeruma false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ThreeWomenWhoCollectTheirKetubah
