import VerifiedTalmud.Catalog
/-! 2:1:3. Rabbi Ḥiyya gives two independent bars. Only both interests together block both offering the whole and eating the remainder under these conditions. If the handful is a proper nonzero portion, the separate handful and remainder exhaust the offering and leave neither portion empty. -/
namespace Talmud.ChiyyaJointMealOffering
open Catalog

def words : List String := ["מִנְחָתָהּ.", "מְלַמֵּד", "שֶׁהִיא", "קְדֹשָׁה", "לִשְׁמָהּ.", "כְּשֵׁם", "שֶׁהִיא", "קְדֹשָׁה", "לִשְׁמָהּ", "כָּךְ", "הִיא", "קְדֹשָׁה", "לִשְׁמוֹ.", "וְתַנֵּי", "רִבִּי", "חִיָיה", "וּפְלִיג.", "לִיקָרֵב", "כָּלִיל", "אֵינָהּ", "יְכוֹלָה", "מִפְּנֵי", "שׁוּתָפוּתָהּ", "שֶׁל", "אִשָּׁה.", "לֵאָכֵל", "אֵינָהּ", "יְכוֹלָה", "מִפְּנֵי", "שׁוּתָפוּתוֹ", "שֶׁלָּאִישׁ.", "אָמַר", "לֵיהּ.", "הַקּוֹמֶץ", "קָרֵב", "לְעַצְמוֹ", "וְהַשְּׁיֵירִים", "קְרֵיבִין", "לְעַצְמָן.", "וְאַתְּ", "אָמַר.", "מִנְחָתָהּ.", "וְאֶלָּא", "מַה", "דְאִישְׁתָּעֵי", "קִרְיָיא", "אִישְׁתָּעֵית", "מַתְנִיתָא.", "וְהֵבִיא", "אֶת", "קָרְבָּנָהּ", "עָלֶיהָ."]

def whole (wife : Bool) := !wife
def edible (husband : Bool) := !husband

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 14).take 2 = ["רִבִּי", "חִיָיה"]) else
  false

theorem textualCase (w h : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 17).take 14 = ["לִיקָרֵב", "כָּלִיל", "אֵינָהּ", "יְכוֹלָה", "מִפְּנֵי", "שׁוּתָפוּתָהּ", "שֶׁל", "אִשָּׁה.", "לֵאָכֵל", "אֵינָהּ", "יְכוֹלָה", "מִפְּנֵי", "שׁוּתָפוּתוֹ", "שֶׁלָּאִישׁ."]) ∧
    ((whole w = false ∧ edible h = false) ↔ w = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases h <;> decide

theorem consequence (k n : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 33).take 6 = ["הַקּוֹמֶץ", "קָרֵב", "לְעַצְמוֹ", "וְהַשְּׁיֵירִים", "קְרֵיבִין", "לְעַצְמָן."]) ∧
    (0 < k → k < n → 0 < n-k ∧ k + (n-k) = n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ChiyyaJointMealOffering
