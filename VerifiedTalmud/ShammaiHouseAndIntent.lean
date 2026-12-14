import VerifiedTalmud.Catalog
/-! 13:1:3. A true flag marks intent of marriage. Rabbi Avin aligns the House of Shammai with this teaching of Rabbi Lazar. The comparison holds everything fixed except intent. -/
namespace Talmud.ShammaiHouseAndIntent
open Catalog

def words : List String := ["מַה", "טַעֲמוֹן", "דְּבֵית", "שַׁמַּי.", "אִם", "אוֹמֵר", "אַתְּ", "כֵּן", "נִמְצֵאתָה", "עוֹשֶׂה", "כָּל", "הַבְּעִילוֹת", "שֶׁבָּעַל", "בְּעִילַת", "זְנוּת.", "אָמַר", "רִבִּי", "אָבִין.", "אַתְיָא", "דְבֵית", "שַׁמַּי", "כְּרִבִי", "לָעְזָר.", "דְּתַנֵּי.", "רִבִּי", "לָעְזָר", "אָמַר.", "אַף", "הַפָּנוּי", "הַבָּא", "עַל", "הַפְּנוּיָה", "שֶׁלֹּא", "לְשׁוּם", "אִישּׁוּת", "הֲרֵי", "זוֹ", "בְעִילַת", "זְנוּת.", "הָדָא", "אָמְרָה.", "עָבְרָה", "וּמֵיאֲנָה", "מִן", "הַנִּישּׂוּאִין", "עַל", "דְּבֵית", "שַׁמַּי", "אֵין", "מֵיאוּנֶיהָ", "מֵיאוּנִין.", "נִכְנְסָה", "לַחוּפָּה", "וְלֹא", "נִבְעֲלָה.", "מַה", "אַתְּ", "עֲבַד", "לָהּ.", "כַּאֲרוּסָה", "כִנְשׂוּאָה.", "אֲרוּסָה", "שֶׁבִּיהוּדָה", "שֶׁלִיבּוֹ", "גַס", "בָּהּ.", "מַה", "אַתְּ", "עֲבַד", "לָהּ.", "כַּאֲרוּסָה", "כִנְשׂוּאָה."]

abbrev licentious (forMarriage : Bool) := !forMarriage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 17).take 1 = ["אָבִין."]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 27).take 12 = ["אַף", "הַפָּנוּי", "הַבָּא", "עַל", "הַפְּנוּיָה", "שֶׁלֹּא", "לְשׁוּם", "אִישּׁוּת", "הֲרֵי", "זוֹ", "בְעִילַת", "זְנוּת."]) ∧
    (licentious m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 18).take 5 = ["אַתְיָא", "דְבֵית", "שַׁמַּי", "כְּרִבִי", "לָעְזָר."]) ∧
    (licentious a ≠ licentious b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShammaiHouseAndIntent
