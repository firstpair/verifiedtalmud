import VerifiedTalmud.Catalog
/-! 6:8:4. Rabbi Yehuda uses purity alone, while Rabbi Meir excludes only impurity outside the Temple. They differ precisely in the impure Temple case. In the four-case table the three rulings agree exactly for pure shaving at the Temple and impure shaving outside. -/
namespace Talmud.MeirAndYehudaOnTheNaziriteHair
open Catalog

def words : List String := ["תַּנֵּי.", "הַכֹּל", "מְשַׁלְּחִין", "תַּחַת", "הַדּוּד", "חוּץ", "מִן", "הַטָּמֵא", "שֶׁבַּגְּבוּלִין.", "הַטָּהוֹר", "שֶׁבַּמִּקְדָּשׁ", "תַּחַת", "הַדּוּד", "שֶׁלְּאָשָׁם", "מֵבִיא.", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "הַטָּהוֹר", "כָּךְ", "וְכָךְ", "מֵבִיא", "הַטָּמֵא", "כָּךְ", "וְכָךְ", "אֵינוֹ", "מֵבִיא.", "וַחֲכָמִים", "אוֹמְרִים.", "הַטָּמֵא", "שֶׁבַּמִּקְדָּשׁ", "וְהַטָּהוֹר", "שֶׁבַּגְּבוּלִין", "אֵינוֹ", "מֵבִיא.", "אֵין", "לָךְ", "מְשַׁלֵּחַ", "תַּחַת", "הַדּוּד", "אֶלָּא", "הַמְגַלֵּחַ", "בְּטַהֲרָה.", "פֶּתַח", "אוֹהֶל", "מוֹעֵד.", "רִבִּי", "מֵאִיר", "אוֹמֵר.", "עַד", "שֶׁיְּהֵא", "רָאוּי", "וְסָמוּךְ.", "וְרַבָּנִין", "אָמְרִין.", "רָאוּי", "אַף", "עַל", "פִּי", "שֶׁאֵינוֹ", "סָמוּךְ.", "סָמוּךְ", "אַף", "עַל", "פִּי", "שֶׁאֵינוֹ", "רָאוּי."]

def meir (pure temple : Bool) := pure || temple
def sages (pure temple : Bool) := pure && temple

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 2 = ["רִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 2 = ["רִבִּי", "יוּדָה"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 4 = ["חוּץ", "מִן", "הַטָּמֵא", "שֶׁבַּגְּבוּלִין."] ∧
     (words.drop 21).take 9 = ["הַטָּהוֹר", "כָּךְ", "וְכָךְ", "מֵבִיא", "הַטָּמֵא", "כָּךְ", "וְכָךְ", "אֵינוֹ", "מֵבִיא."]) ∧
    (meir p t ≠ p ↔ p = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (p t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 8 = ["וַחֲכָמִים", "אוֹמְרִים.", "הַטָּמֵא", "שֶׁבַּמִּקְדָּשׁ", "וְהַטָּהוֹר", "שֶׁבַּגְּבוּלִין", "אֵינוֹ", "מֵבִיא."]) ∧
    ((meir p t = p ∧ p = sages p t) ↔ p = t) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.MeirAndYehudaOnTheNaziriteHair
