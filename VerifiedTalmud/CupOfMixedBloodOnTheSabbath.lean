import VerifiedTalmud.Catalog
/-! 5:8:1–2. Rabbi Yehuda (bar Ilai, the Tanna of the mishna) said so and the Sages did not agree; the function is true only for his view and for the mixture. Rebbi Jonathan (the Amora of the Jerusalem Talmud) says not every rabbinic prohibition was permitted in the Temple; the model permits one only where it is also needed, as with the benches made for the priests. -/
namespace Talmud.CupOfMixedBloodOnTheSabbath
open Catalog

def paragraph1 : List String := ["משנה:", "כְּמַעֲשֵׂהוּ", "בַחוֹל", "כָּךְ", "מַעֲשֵׂהוּ", "בַשַּׁבָּת", "אֶלָּא", "שֶׁהַכֹּהֲנִים", "מְדִיחִין", "אֶת", "הָעֲזָרָה", "שֶׁלֹּא", "בִרְצוֹן", "חֲכָמִים.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "כּוֹס", "הָיָה", "מְמַלֵּא", "מִדַּם", "הַתַּעֲרוֹבֶת", "וּזְרָקוֹ", "זְרִיקָה", "אַחַת", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ", "וְלֹא", "הוֹדוּ", "לוֹ", "חֲכָמִים:"]
def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹנָתָן.", "לֹא", "כָל", "שְׁבוּת", "הִתִּירוּ", "בַמִּקְדָּשׁ.", "וְהָיוּ", "הַכֹּהֲנִים", "מִשְׁתַּקְּעִין", "בַּדָּם", "עַד", "אַרְכּוֹבוֹתֵיהֶן.", "כֵּיצַד", "הָיוּ", "עוֹשִׂין.", "מַסְטָוִיּוֹת", "הָיוּ", "עוֹשִׂין", "לָהֶן."]

def words : List String := paragraph1 ++ paragraph2
abbrev cupPoured (sage : Person) (mixture : Bool) : Bool := decide (sage = «rabbi-yehudah-b-ilai») && mixture
abbrev shevutAllowed (rabbinic needed : Bool) : Bool := rabbinic && needed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 34).take 2 = ["רִבִּי", "יוֹנָתָן."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 17).take 5 = ["כּוֹס", "הָיָה", "מְמַלֵּא", "מִדַּם", "הַתַּעֲרוֹבֶת"]) ∧
    (cupPoured «rabbi-yehudah-b-ilai» true = true ∧ cupPoured «rabbi-yehudah-b-ilai» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r n : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 36).take 5 = ["לֹא", "כָל", "שְׁבוּת", "הִתִּירוּ", "בַמִּקְדָּשׁ."]) ∧
    (shevutAllowed r n = true ↔ r = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases n <;> decide

end Talmud.CupOfMixedBloodOnTheSabbath
