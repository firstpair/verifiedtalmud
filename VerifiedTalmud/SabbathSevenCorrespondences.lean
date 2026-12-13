import VerifiedTalmud.Catalog
/-! 2:2:8. Rabbi Isaac counts voices and Rabbi Yudan counts mentions of the divine name. Both yield seven Sabbath blessings. A total satisfying both correspondences is seven, so the two explanations cannot be added to obtain the number of blessings. -/
namespace Talmud.SabbathSevenCorrespondences
open Catalog

def words : List String := ["שֶׁבָע", "שֶׁלְשַׁבָּת", "מְנַיִין.", "אָמַר", "רִבִּי", "יִצְחָק.", "כְּנֶגֶד", "שִׁבְעָה", "קוֹלוֹת", "שֶׁכָּתוּב", "בְּהָבוּ", "לָיי", "בְּנֵי", "אֵלִים.", "אָמַר", "רִבִּי", "יוּדָן", "עַנְתוֹנְדְּרַיָּא.", "כְּנֶגֶד", "שֶׁבָע", "אַזְכָּרוֹת", "שֶׁכָּתוּב", "בְּמִזְמוֹר", "שִׁיר", "לְיוֹם", "הַשַּׁבָּת."]

def count (p : Person) : Nat := if p = «rabbi-yitzhak» then 7 else if p = «rebbi-yudan-antordiyya» then 7 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 4).take 2 = ["רִבִּי", "יִצְחָק."]) else
  if p = «rebbi-yudan-antordiyya» then decide ((words.drop 15).take 3 = ["רִבִּי", "יוּדָן", "עַנְתוֹנְדְּרַיָּא."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rebbi-yudan-antordiyya» = true ∧
     (words.drop 6).take 3 = ["כְּנֶגֶד", "שִׁבְעָה", "קוֹלוֹת"] ∧
     (words.drop 18).take 3 = ["כְּנֶגֶד", "שֶׁבָע", "אַזְכָּרוֹת"]) ∧
    (count «rabbi-yitzhak» = count «rebbi-yudan-antordiyya» ∧ count «rebbi-yudan-antordiyya» = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rebbi-yudan-antordiyya» = true ∧
     (words.drop 0).take 3 = ["שֶׁבָע", "שֶׁלְשַׁבָּת", "מְנַיִין."]) ∧
    (n = count «rabbi-yitzhak» → n = count «rebbi-yudan-antordiyya» → n < count «rabbi-yitzhak» + count «rebbi-yudan-antordiyya») := by
  refine ⟨by decide, ?_⟩
  have h : count «rabbi-yitzhak» = 7 ∧ count «rebbi-yudan-antordiyya» = 7 := by decide
  omega

end Talmud.SabbathSevenCorrespondences
