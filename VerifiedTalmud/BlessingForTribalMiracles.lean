import VerifiedTalmud.Catalog
/-! 9:1:3. The flags mark the view that each tribe is called a congregation and a miracle done for one tribe. On that view the miracle is communal and a blessing is due. Only all the tribes together are a congregation, so a miracle for one tribe needs no blessing. Joab ben Ẓeruiah and Ḥananiah, Mishael and Azariah are the examples of a famous person and of those through whom the Name was sanctified. -/
namespace Talmud.BlessingForTribalMiracles
open Catalog

def words : List String := ["מַהוּ", "שֶׁיְּבָרֵךְ", "אָדָם", "עַל", "נִסֵּי", "אָבִיו", "וְעַל", "נִסֵּי", "רַבּוֹ.", "וְאִם", "הָיָה", "אָדָם", "מְסוּיָים", "כְּגוֹן", "יוֹאָב", "בֶּן", "צְרוּיָה", "וַחֲבֵירָיו.", "וְאָדָם", "שֶׁנִּקְדַּשׁ", "בּוֹ", "שֶׁם", "שָׁמַיִם", "כְּגוֹן", "חֲנַנְיָה", "מִישָׁאֵל", "וַעֲזַרְיָה.", "וְנִסֵּי", "שְׁבָטִים", "מַהוּ", "שֶׁיְּבָרֵךְ.", "מַאן", "דְּאָמַר", "כָּל", "שֵׁבֶט", "וְשֵׁבֶט", "אִיקְרֵי", "קָהָל", "צָרִיךְ", "לְבָרֵךְ.", "מַאן", "דְּאָמַר", "כָּל", "הַשְּׁבָטִים", "קְרוּיִין", "קָהָל", "אֵין", "צָרִיךְ", "לְבָרֵךְ."]

abbrev mustBless (eachTribeCongregation tribalMiracle : Bool) : Bool := tribalMiracle && eachTribeCongregation

def inPassage (p : Person) : Bool :=
  if p = «yoav» then decide ((words.drop 14).take 3 = ["יוֹאָב", "בֶּן", "צְרוּיָה"]) else
  if p = «chananiah-mishael-and-azariah» then decide ((words.drop 24).take 2 = ["חֲנַנְיָה", "מִישָׁאֵל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «yoav» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     (words.drop 31).take 8 = ["מַאן", "דְּאָמַר", "כָּל", "שֵׁבֶט", "וְשֵׁבֶט", "אִיקְרֵי", "קָהָל", "צָרִיךְ"]) ∧
    (mustBless e true = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t : Bool) :
    (inPassage «yoav» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     (words.drop 42).take 6 = ["כָּל", "הַשְּׁבָטִים", "קְרוּיִין", "קָהָל", "אֵין", "צָרִיךְ"]) ∧
    (mustBless false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BlessingForTribalMiracles
