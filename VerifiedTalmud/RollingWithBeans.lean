import VerifiedTalmud.Catalog
/-! 5:3:3–5. A true flag means the poor came. There they caused their own loss by not coming. Rabbi Meir forbids rolling and the owner’s loss is assessed. The Rabbis roll and the loss of the poor is assessed, paid according to Rabbi Yona to the poor of that town. -/
namespace Talmud.RollingWithBeans
open Catalog

def paragraph3 : List String := ["מֻחְלְפָא", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יְהוּדָה.", "תַּמָּן", "הוּא", "אָמַר", "כְּשֵׁם", "שֶׁהוּא", "מֵידָל", "בְּשֶׁלּוֹ", "כָּךְ", "הוּא", "מֵידָל", "בְּשֶׁל", "עֲנִיִים.", "וְכֹא", "הוּא", "אָמַר", "הָכִין.", "תַּמָּן", "הֵן", "גָּרְמוּ", "לְעַצְמָן", "וְלֹא", "בָאוּ.", "בְּרַם", "הָכָא", "הֲרֵי", "בָּאוּ."]
def paragraph4 : List String := ["מֻחְלְפָא", "שִׁיטָּתִין", "דְּרַבָּנִין.", "תָּמַּן", "אִינּוּן", "אָמְרִין", "אִם", "הֶזֵּיקוֹ", "מְרוּבָּה", "עַל", "שֶׁל", "עָנִי.", "וְכֹא", "אִינּוּן", "אָמְרִין", "הָכֵין.", "תַּמָּן", "אֶפְשַּׁר", "בְּרַם", "הָכָא", "אֵיפְשַׁר."]
def paragraph5 : List String := ["וְהָא", "רִבִּי", "מֵאִיר", "אָמַר", "אֵין", "מְגַלְגְּלִין", "וְשָׁמִין", "שֶׁל", "בַּעַל", "הַבַּיִת", "בְּהֶפְסֵידוֹ.", "וְהָא", "רַבָּנִין", "אָמְרִין", "מְגַלְגְּלִין", "וְשָׁמִין", "לָעֲנִיִים", "בְּהֶפְסֵידָן.", "וּלְמִי", "הוּא", "מְשַׁלֵּם.", "אָמַר", "רִבִּי", "יוֹנָה", "לָעֲנִיֵי", "אוֹתָהּ", "הָעִיר", "דְּלָא", "כֵן", "מַה", "נָן", "אָמְרִין.", "אָמַר", "רִבִּי", "חִיָיא", "בַּר", "אָדָא", "לְמִידַּת", "הַדִּין", "נִצְרְכָה."]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev mayThin (poorCame : Bool) := !poorCame
abbrev rolls (meirView : Bool) := !meirView
abbrev assessedForPoor (rolled : Bool) := rolled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 52).take 3 = ["רִבִּי", "מֵאִיר", "אָמַר"]) else
  if p = «rabbi-yonah» then decide ((words.drop 73).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 20).take 5 = ["תַּמָּן", "הֵן", "גָּרְמוּ", "לְעַצְמָן", "וְלֹא"]) ∧
    (mayThin c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 55).take 5 = ["אֵין", "מְגַלְגְּלִין", "וְשָׁמִין", "שֶׁל", "בַּעַל"]) ∧
    (assessedForPoor (rolls m) = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RollingWithBeans
