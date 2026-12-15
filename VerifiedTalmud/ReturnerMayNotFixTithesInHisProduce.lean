import VerifiedTalmud.Catalog
/-! 3:2:5–6. The flags say he is the buyer and that he returns them. The rule was enacted for a buyer and not for one who returns. Rebbi Ḥinena, who says this, is left unnamed: several catalog entries share the spelling and the Hebrew does not settle which. The first flag says he was still selecting, the second that the better vegetables are of the same kind. While selecting he may return them, whether the other load is of the same kind or of another. -/
namespace Talmud.ReturnerMayNotFixTithesInHisProduce
open Catalog

def paragraph5 : List String := ["וְלֹא", "נִמְצָא", "עוֹשֶׂה", "תְקָלָה", "לַבָּאִים", "אַחֲרָיו.", "עוֹשֶׂה", "אוֹתָן", "צִיבּוּר", "לְפָנָיו.", "וְיִקְבַּע", "אוֹתָן", "לְתוֹךְ", "פֵּירוֹתָיו.", "וְלֹא", "כֵן", "תַּנִּי", "קוֹבֵעַ", "הוּא", "אָדָם", "מַעְשְׂרוֹתָיו", "שֶׁל", "חֲבֵירוֹ", "לְתוֹךְ", "פֵּירוֹתָיו", "וַאֲפִילוּ", "עוֹשֶׂה", "תְקָלָה", "לַבָּאִים", "אַחֲרָיו.", "אָמַר", "רִבִּי", "חִינְנָא", "תִּיקְּנוּ", "בְלוֹקֵחַ", "וְלֹא", "תִיקְּנוּ", "בְּמַחֲזִיר."]
def paragraph6 : List String := ["כֵּינִי", "מַתְנִיתָא", "הָיָה", "עוֹמֵד", "וּבוֹרֵר.", "עַד", "כְּדוֹן", "בְּאוֹתוֹ", "הַמִּין", "אֲפִילוּ", "מִין", "אַחֵר."]

def words : List String := paragraph5 ++ paragraph6
abbrev mayFixInOwn (buyer returner : Bool) : Bool := buyer && !returner
abbrev mayReturn (selecting sameKind : Bool) : Bool := selecting

theorem textualCase (r : Bool) :
    ((words.drop 33).take 4 = ["תִּיקְּנוּ", "בְלוֹקֵחַ", "וְלֹא", "תִיקְּנוּ"]) ∧
    (mayFixInOwn true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (k : Bool) :
    ((words.drop 43).take 6 = ["עַד", "כְּדוֹן", "בְּאוֹתוֹ", "הַמִּין", "אֲפִילוּ", "מִין"]) ∧
    (mayReturn true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ReturnerMayNotFixTithesInHisProduce
