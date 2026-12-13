import VerifiedTalmud.Catalog
/-! 1:4:6. Under Rabbi Meir’s stated exemption for a whole payment, observing no charge is compatible with a statutory surcharge exactly when the exemption applies. Taking conformity to the coin shown to Moses as the whole-payment condition, the two possible classifications of the surcharge differ only for a payment that fails this condition. -/
namespace Talmud.MeirOnTheSurcharge
open Catalog

def words : List String := ["אֵילּוּ", "חַיָיבִין", "בַּקּוֹלָּבּוֹן", "כול׳.", "מַתְנִיתָא", "דְרִבִּי", "מֵאִיר.", "דְּרִבִּי", "מֵאִיר", "אָמַר.", "אַף", "עַל", "פִּי", "שֶׁאֵין", "שִׁקְלוֹ", "תוֹרָה", "קוֹלָּבּוֹנוֹ", "תוֹרָה.", "סָבַר", "רִבִּי", "מֵאִיר", "בְּנוֹתֵן", "שִׁקְלוֹ", "שָׁלֵם", "שֶׁהוּא", "פָטוּר", "מִן", "הַקּוֹלָּבּוֹן.", "אָמַר", "רִבִּי", "מֵאִיר.", "כְּמִין", "מַטְבֵּעַ", "שֶׁלְאֵשׁ", "הוֹצִיא", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "מִתַּחַת", "כִּסֵּא", "כְבוֹדוֹ", "וְהַרְאֲהוּ", "לְמֹשֶׁה.", "אְמַר", "לוֹ.", "זֶה", "יִתְּנוּ.", "כָּזֶה", "יִתְּנוּ."]

def charge (statutory whole : Bool) := statutory && !whole

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 29).take 2 = ["רִבִּי", "מֵאִיר."]) else
  if p = «moses» then decide ((words.drop 42).take 1 = ["לְמֹשֶׁה."]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «moses» = true ∧
     (words.drop 10).take 8 = ["אַף", "עַל", "פִּי", "שֶׁאֵין", "שִׁקְלוֹ", "תוֹרָה", "קוֹלָּבּוֹנוֹ", "תוֹרָה."] ∧
     (words.drop 21).take 7 = ["בְּנוֹתֵן", "שִׁקְלוֹ", "שָׁלֵם", "שֶׁהוּא", "פָטוּר", "מִן", "הַקּוֹלָּבּוֹן."]) ∧
    ((charge s w = false ∧ s = true) ↔ s = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «moses» = true ∧
     (words.drop 31).take 3 = ["כְּמִין", "מַטְבֵּעַ", "שֶׁלְאֵשׁ"] ∧
     (words.drop 41).take 2 = ["וְהַרְאֲהוּ", "לְמֹשֶׁה."] ∧
     (words.drop 45).take 4 = ["זֶה", "יִתְּנוּ.", "כָּזֶה", "יִתְּנוּ."]) ∧
    (charge true w ≠ charge false w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MeirOnTheSurcharge
