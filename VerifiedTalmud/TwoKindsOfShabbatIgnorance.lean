import VerifiedTalmud.Catalog
/-! 7:1:11. Rabbi Zeira reports Rav Ḥisda and Rabbi Ila reports Reish Lakish. Their case and the proposed reverse case exhaust exactly the situations where awareness differs between the day and the work. Swapping awareness of the day with awareness of the act exchanges the cases and no one case meets both descriptions. The symmetry concerns the premises alone. -/
namespace Talmud.TwoKindsOfShabbatIgnorance
open Catalog

def words : List String := ["הָא", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "חִסְדָּא", "וְרִבִּי", "אִילָא", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "תְּרֵיהוֹן", "אָמְרִין.", "בִּזְדוֹן", "שַׁבָּת", "וּבְשִׁגְגַת", "מְלָאכוֹת", "שְׁאָלוֹ.", "וְיֵשׁ", "אָדָם", "מִתְחַיֵיב", "עַל", "הַזָּדוֹן.", "אַתְּ", "נוֹתֵן", "שִׁגְגַת", "מְלָאכוֹת", "עַל", "זְדוֹן", "שַׁבָּת.", "וְדִכְוָותָהּ.", "שׁוֹגֵג", "בַּשַּׁבָּת", "וּמֵזִיד", "בִּמְלָאכָה.", "אַתְּ", "נוֹתֵן", "שִׁגְגַת", "שַׁבָּת", "עַל", "זְדוֹן", "מְלָאכוֹת", "לְחַיֵיב", "עַל", "כָּל", "אַחַת", "וָאַחַת.", "וְלֵית", "לְרִבִּי", "אֱלִעֶזֶר", "לְאַחַת.", "לְחַיֵיב", "עַל", "כָּל", "אַחַת", "וָאַחַת.", "אַשְׁכַּח", "תַּנֵּי", "בְשֵׁם", "רִבִּי", "אֱלִיעֶזֶר.", "גָּדוֹל", "שֶׁנִּשְׁבָּה", "לְבֵין", "הַגּוֹיִם", "חַיָיב", "עַל", "כָּל", "אַחַת", "וָאַחַת."]

def first (dayKnown actKnown : Bool) := dayKnown && !actKnown
def reversedCase (dayKnown actKnown : Bool) := !dayKnown && actKnown

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["רַב", "חִסְדָּא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 6).take 2 = ["וְרִבִּי", "אִילָא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false

theorem textualCase (d a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 5 = ["בִּזְדוֹן", "שַׁבָּת", "וּבְשִׁגְגַת", "מְלָאכוֹת", "שְׁאָלוֹ."] ∧
     (words.drop 33).take 4 = ["שׁוֹגֵג", "בַּשַּׁבָּת", "וּמֵזִיד", "בִּמְלָאכָה."]) ∧
    ((first d a || reversedCase d a) = true ↔ d ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem consequence (d a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 25).take 7 = ["אַתְּ", "נוֹתֵן", "שִׁגְגַת", "מְלָאכוֹת", "עַל", "זְדוֹן", "שַׁבָּת."] ∧
     (words.drop 37).take 7 = ["אַתְּ", "נוֹתֵן", "שִׁגְגַת", "שַׁבָּת", "עַל", "זְדוֹן", "מְלָאכוֹת"]) ∧
    (first d a = reversedCase a d ∧ (first d a && reversedCase d a) = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.TwoKindsOfShabbatIgnorance
