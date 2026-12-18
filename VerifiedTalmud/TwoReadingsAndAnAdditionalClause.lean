import VerifiedTalmud.Catalog
/-! 8:5:3. Compare the two printed pairs of alternatives. Use the same editorial convention for both positions. This only describes the wording of the historical passage. Keep the shared words from the second description through the other dogs’ response. The separate closing opinion is outside this segment. -/
namespace Talmud.TwoReadingsAndAnAdditionalClause
open Catalog

def words : List String := ["סִימָנֵי", "כֶּלֶב", "שׁוֹטֶה.", "פִּיו", "(סָתוּם)", "[פְּתוּחָה].", "רִירוֹ", "יוֹרֵד.", "אָזְנָיו", "סְרוּחוֹת.", "זְנָבוֹ", "נָתוּן", "בֵּין", "שְׁתֵּי", "יְרֵיכוֹתָיו.", "מְהַלֵּךְ", "לִצְדָּדִין.", "וְהַכְּלָבִים", "נוֹבְחִין", "בּוֹ.", "וְיֶשׁ", "אוֹמְרִים.", "אַף", "הוּא", "נוֹבֵחַ", "וְאֵין", "קוֹלוֹ", "(הוֹלֵךְ)", "[נִשְׁמַע]."]

def variants1867 (bracket : Bool) := (words[if bracket then 5 else 4]?, words[if bracket then 28 else 27]?)
def core1867 (bracket : Bool) := ((variants1867 bracket).1, (words.drop 6).take 14)

theorem textualCase (a b : Bool) :
    ((words.drop 3).take 3 = ["פִּיו", "(סָתוּם)", "[פְּתוּחָה]."] ∧
     (words.drop 26).take 3 = ["קוֹלוֹ", "(הוֹלֵךְ)", "[נִשְׁמַע]."]) ∧
    (((variants1867 a).1 = (variants1867 b).1 ↔ a = b) ∧ ((variants1867 a).2 = (variants1867 b).2 ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 17).take 3 = ["וְהַכְּלָבִים", "נוֹבְחִין", "בּוֹ."] ∧
     (words.drop 20).take 2 = ["וְיֶשׁ", "אוֹמְרִים."]) ∧
    ((core1867 a).2 = (core1867 b).2 ∧ (core1867 a = core1867 b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoReadingsAndAnAdditionalClause
