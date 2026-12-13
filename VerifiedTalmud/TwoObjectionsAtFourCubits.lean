import VerifiedTalmud.Catalog
/-! 4:2:4. Rabbi Yona reports Rav Hoshaya’s alternatives. For distances strictly inside and strictly outside four cubits the two objections are mutually exclusive. This comparison leaves the boundary itself aside. If both spatial tests are taken strictly, only equality escapes both. The text instead resolves the case through successive acts of consecration. This arithmetic observation does not assign a legal status to the endpoint. -/
namespace Talmud.TwoObjectionsAtFourCubits
open Catalog

def words : List String := ["רִבִּי", "יוֹנָה", "אָמַר", "רַב", "הוֹשַׁעְיָא", "בְּעִי", "מַה", "נָן", "קַיָימִין", "אִם", "בְּתוֹךְ", "אַרְבַּע", "אַמּוֹת", "עָשִׁיר", "הוּא.", "אִם", "בְּחוּץ", "לְאַרְבַּע", "אַמּוֹת", "וְיֵשׁ", "אָדָם", "מַקְדִּישׁ", "דָּבָר", "שֶׁאֵינוֹ", "שֶׁלּוֹ.", "וְקִיַימְּנוּהָ", "בְּמַקְדִּישׁ", "רִאשׁוֹן", "רִאשׁוֹן."]

def objections (d : Nat) := (decide (d < 4), decide (4 < d))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rav-hoshaya» then decide ((words.drop 3).take 2 = ["רַב", "הוֹשַׁעְיָא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 9).take 6 = ["אִם", "בְּתוֹךְ", "אַרְבַּע", "אַמּוֹת", "עָשִׁיר", "הוּא."] ∧
     (words.drop 15).take 10 = ["אִם", "בְּחוּץ", "לְאַרְבַּע", "אַמּוֹת", "וְיֵשׁ", "אָדָם", "מַקְדִּישׁ", "דָּבָר", "שֶׁאֵינוֹ", "שֶׁלּוֹ."]) ∧
    (objections d ≠ (true,true)) := by
  refine ⟨by decide, ?_⟩
  simp [objections] <;> omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 9).take 4 = ["אִם", "בְּתוֹךְ", "אַרְבַּע", "אַמּוֹת"] ∧
     (words.drop 15).take 4 = ["אִם", "בְּחוּץ", "לְאַרְבַּע", "אַמּוֹת"] ∧
     (words.drop 25).take 4 = ["וְקִיַימְּנוּהָ", "בְּמַקְדִּישׁ", "רִאשׁוֹן", "רִאשׁוֹן."]) ∧
    (objections d = (false,false) ↔ d = 4) := by
  refine ⟨by decide, ?_⟩
  simp [objections] <;> omega

end Talmud.TwoObjectionsAtFourCubits
