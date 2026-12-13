import VerifiedTalmud.Catalog
/-! 2:3:5. The correspondence of ten commandments to ten gerah per contributor. No claim about the origin of the obligation is inferred from arithmetic. -/
namespace Talmud.TenGerahCorrespondence
open Catalog

def words : List String := ["כְּתִיב", "זֶה", "יִתְּנוּ", "כָּל", "הָעוֹבֵר", "עַל", "הַפְּקוּדִים", "וגו׳.", "רִבִּי", "יוּדָה", "וְרִבִּי", "נְחֶמְיָה.", "חַד", "אָמַר.", "לְפִי", "שֶׁחָטְאוּ", "בְמַחֲצִית", "הַיּוֹם", "יִתְנוּ", "מַחֲצִית", "הַשֶּׁקֶל.", "וְחָרָנָה", "אָמַר.", "לְפִי", "שֶׁחָטְאוּ", "בְשֵׁשׁ", "שָׁעוֹת", "יִתְנוּ", "מַחֲצִית", "הַשֶּׁקֶל", "דַּעֲבַד", "שִׁיתָּא", "גְרַמָּסִין.", "רִבִּי", "יְהוֹשֻׁעַ", "בֵּירִבִּי", "נְחֶמְיָה", "בְשֵׁם", "רַבָּן", "יוֹחָנָן", "בֶּן", "זַכַּיי.", "לְפִי", "שֶׁעִיבְּרוּ", "עַל", "עֲשֶׂרֶת", "הַדִּיבְּרוֹת", "יְהֵא", "נוֹתֵן", "כָּל", "אֶחָד", "וְאֶחָד", "עֲשֶׂרֶת", "גֵּרָה.", "רִבִּי", "בֶּרֶכְיָה", "רִבִּי", "לֵוִי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "לְפִי", "שֶׁמָּכְרוּ", "בְכוֹרָהּ", "שֶׁל", "רָחֵל", "בְּעֶשְׂרִים", "כֶּסֶף", "יְהֵא", "כָל", "אֶחָד", "וְאֶחָד", "[פוֹדֶה", "אֶת]", "בְּנוֹ", "בְכוֹרוֹ", "בּעֶשְׂרִים", "כֶּסֶף.", "רִבִּי", "פִּינְחָס", "בְּשֵׁם", "רִבִּי", "לֵוִי.", "לְפִי", "שֶׁמָּכְרוּ", "בְכוֹרָהּ", "שֶׁל", "רָחֵל", "בְּעֶשְׂרִים", "כֶּסֶף", "וְנָפַל", "לְכָל", "אֶחָד", "וְאֶחָד", "מֵהֶן", "טִבַּע", "לְפִיכַךְ", "יְהֵא", "כָל", "אֶחָד", "וְאֶחָד", "נוֹתֵן", "שִׁקְלוֹ", "טִבַּע."]

def payment (contributors : Nat) := contributors * 10

def inPassage (p : Person) : Bool :=
  if p = «rebbi-joshua-b-rebbi-nehemiah» then decide ((words.drop 33).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֵּירִבִּי", "נְחֶמְיָה"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 38).take 4 = ["רַבָּן", "יוֹחָנָן", "בֶּן", "זַכַּיי."]) else
  false

theorem oneMore (n : Nat) :
    (inPassage «rebbi-joshua-b-rebbi-nehemiah» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 42).take 12 = ["לְפִי", "שֶׁעִיבְּרוּ", "עַל", "עֲשֶׂרֶת", "הַדִּיבְּרוֹת", "יְהֵא", "נוֹתֵן", "כָּל", "אֶחָד", "וְאֶחָד", "עֲשֶׂרֶת", "גֵּרָה."]) ∧
    (payment (n + 1) = payment n + 10) := by
  refine ⟨by decide, ?_⟩
  unfold payment
  omega

theorem splitGroups (a b : Nat) :
    (inPassage «rebbi-joshua-b-rebbi-nehemiah» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 49).take 5 = ["כָּל", "אֶחָד", "וְאֶחָד", "עֲשֶׂרֶת", "גֵּרָה."]) ∧
    (payment (a + b) = payment a + payment b) := by
  refine ⟨by decide, ?_⟩
  exact Nat.add_mul a b 10

end Talmud.TenGerahCorrespondence
