import VerifiedTalmud.Catalog
/-! 8:10:3. The wise person and the double sense of head. -/
namespace Talmud.BeginningAndEnd
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "מֵאִיר.", "כְּתִיב", "הֶחָכָם", "עֵינָיו", "בְּרֹאשׁוֹ.", "הַכְּסִיל", "בְּמַה.", "בְּרַגְלָיו.", "אָמַר", "רִבִּי", "אַבָּא", "מָרִי.", "הֶחָכָם", "עַד", "שֶׁהוּא", "בְּרֹאשׁוֹ", "שֶׁלְּדָבָר", "הוּא", "יוֹדֵעַ", "מַה", "בְּסוֹפוֹ.", "גַד", "גְּדוּד", "יְגוּדֶּנּוּ.", "גַיְיסָא", "אָתִי", "מְגַיְיסַתֵּיהּ", "וְהוּא", "מְגַיֵיס", "לֵיהּ."]

def phrase (p : Person) := if p = «rabbi-meir» then (words.drop 4).take 3 else if p = «rebbi-abba-mari» then (words.drop 14).take 9 else []
theorem shared : (phrase «rabbi-meir»).head? = (phrase «rebbi-abba-mari»).head? ∧
    words[6]? = some "בְּרֹאשׁוֹ." ∧ words[17]? = some "בְּרֹאשׁוֹ" := by decide
theorem difference : (phrase «rebbi-abba-mari»).getLast? = some "בְּסוֹפוֹ." ∧
    (phrase «rabbi-meir»).length + 6 = (phrase «rebbi-abba-mari»).length ∧ words[9]? = some "בְּרַגְלָיו." := by decide

end Talmud.BeginningAndEnd
