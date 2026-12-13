import VerifiedTalmud.Catalog
/-! 5:7:4. The two enumerations differ on exactly the indices four through forty-three when the count begins at one. The same difference appears for validity and disqualification. Treating each of the three units as just seven acts would leave twenty-two of the forty-three unaccounted for. The count of divisions alone cannot be multiplied by seven to recover the individual tally. -/
namespace Talmud.AtonementBySeriesOrByAct
open Catalog

def words : List String := ["רַבָּנִן", "אָמְרֵי.", "שָׁלֹשׁ", "לָכּוֹשֶׁר", "וְשָׁלֹשׁ", "לִפְסוּל.", "רִבִּי", "לָעְזָר", "וְרִבִּי", "שִׁמְעוֹן", "אוֹמְרִין.", "אַרְבָּעִים", "וְשָׁלֹשׁ", "לָכּוֹשֶׁר", "וְאַרְבָּעִים", "וְשָׁלֹשׁ", "לִפְסוּל.", "וְרַבָּנִן", "אָמְרֵי.", "כָּל", "שֶׁבַע", "וְשֶׁבַע", "כַּפָּרָה", "בִּפְנֵי", "עַצְמָהּ.", "[רִבִּי", "אֶלְעָזָר", "וְרִבִּי", "שִׁמְעוֹן", "אָמְרֵי.", "כָּל", "אֶחָד", "וְאֶחָד", "כַּפָּרָה", "בִּפְנֵי", "עַצְמוֹ.]", "רִבִּי", "זְעוּרָה", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "טַעֲמָא", "דְרִבִּי", "לָעְזָר", "בֵירִבִּי", "שִׁמְעוֹן.", "וְכִלָּה", "מִכַּפֵּר", "אֶת", "הַקּוֹדֶשׁ.", "אֲפִילוּ", "אֵין", "שָׁם", "אֶלָּא", "מַתָּנָה", "אַחַת", "אָמְרָת", "הַתּוֹרָה", "כִלָּה."]

def series (n : Nat) := n ≤ 3
def individual (n : Nat) := n ≤ 43

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 36).take 2 = ["רִבִּי", "זְעוּרָה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 2 = ["וְרִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 4 = ["שָׁלֹשׁ", "לָכּוֹשֶׁר", "וְשָׁלֹשׁ", "לִפְסוּל."] ∧
     (words.drop 11).take 6 = ["אַרְבָּעִים", "וְשָׁלֹשׁ", "לָכּוֹשֶׁר", "וְאַרְבָּעִים", "וְשָׁלֹשׁ", "לִפְסוּל."]) ∧
    ((individual n ∧ ¬ series n) ↔ 4 ≤ n ∧ n ≤ 43) := by
  refine ⟨by decide, ?_⟩
  unfold individual series
  omega

theorem consequence (total grouped : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 6 = ["כָּל", "שֶׁבַע", "וְשֶׁבַע", "כַּפָּרָה", "בִּפְנֵי", "עַצְמָהּ."] ∧
     (words.drop 30).take 6 = ["כָּל", "אֶחָד", "וְאֶחָד", "כַּפָּרָה", "בִּפְנֵי", "עַצְמוֹ.]"]) ∧
    (total = 43 → grouped = 3 * 7 → total - grouped = 22) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AtonementBySeriesOrByAct
