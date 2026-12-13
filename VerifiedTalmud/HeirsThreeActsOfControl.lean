import VerifiedTalmud.Catalog
/-! 9:3:3. Apply Rabbi Yaakov bar Zavdi’s report to a later seizure by a creditor. Moving the goat changes the stated ground for recovery only absent both sale and pledge. In the three alternatives, either sale or pledge alone supplies a prior act of control. Swapping their places preserves the outcome. -/
namespace Talmud.HeirsThreeActsOfControl
open Catalog

def words : List String := ["הִיא", "אַרְמָלְתָא", "תְּפָסָת", "אַמְהָתָא.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יִצְחָק.", "אָמַר.", "תְּפָסָת", "תְּפָסָת.", "רִבִּי", "אִימִּי", "מַפִּיק", "מִינָּהּ.", "דְּהִיא", "סָבְרָה", "דִידָּהּ", "וְלֵית", "אִינּוּן", "דִּידָּהּ.", "כְּהָדָא.", "אִילֵּין", "בְּנֵי", "שַׁמַּי", "דִּדְמָךְ", "אֲבוּהוֹן", "שְׁבַק", "לָהוֹן", "אֲבוּהוֹן", "עֵז.", "אָתָא", "מָרִי", "חוֹבָה", "וּנְסָתָהּ.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "אַבָּהוּ", "וְאָמַר.", "דִּידֵּהּ", "נְסַב.", "לֹא", "כֵן", "תַּנֵּי.", "יוֹרֵשׁ", "וּבַעַל", "חוֹב", "שֶׁקָּדַם", "אֶחָד", "מֵהֶן", "וְתָפַס", "[אֵין]", "מוֹצִיאין", "מִיָּדוֹ.", "דַּהֲווֹן", "סָבְרִין", "דְּאִינּוּן", "דִּידְּהוֹן", "וְלֵית", "אִינּוּן", "דִּידְּהוֹן.", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי.", "מוֹדֶה", "רִבִּי", "אַבָּהוּ", "שֶׁאִם", "מְכָרוּהָ", "אוֹ", "מַשְׁכְּנוּהָ", "אוֹ", "טִילְטְלוּהָ", "מִמָּקוֹם", "לְמָקוֹם", "וְאַחַר", "כָּךְ", "בָּא", "בַּעַל", "חוֹב", "וְתָפַס", "מוֹצִיאִין", "מִיָּדוֹ."]

def recover (sold pledged moved : Bool) := sold || pledged || moved

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 39).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 65).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי."]) else
  if p = «rabbi-ammi» then decide ((words.drop 12).take 2 = ["רִבִּי", "אִימִּי"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 72).take 8 = ["שֶׁאִם", "מְכָרוּהָ", "אוֹ", "מַשְׁכְּנוּהָ", "אוֹ", "טִילְטְלוּהָ", "מִמָּקוֹם", "לְמָקוֹם"] ∧
     (words.drop 55).take 2 = ["מוֹצִיאין", "מִיָּדוֹ."]) ∧
    (recover s p true ≠ recover s p false ↔ s = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (s p m : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 73).take 3 = ["מְכָרוּהָ", "אוֹ", "מַשְׁכְּנוּהָ"] ∧
     (words.drop 80).take 6 = ["וְאַחַר", "כָּךְ", "בָּא", "בַּעַל", "חוֹב", "וְתָפַס"]) ∧
    (recover s p m = recover p s m ∧ recover true false m = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> cases m <;> decide

end Talmud.HeirsThreeActsOfControl
