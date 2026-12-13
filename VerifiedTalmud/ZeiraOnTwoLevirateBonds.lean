import VerifiedTalmud.Catalog
/-! 3:3:4. Rabbi Zeira contrasts two surviving brothers and no prior declaration with a single brother and a prior declaration. The two cases give distinct results under the stated conditions. In this two-condition comparison a prior declaration blocks a further bond independently of the number of brothers. Only in its absence can changing that number matter. -/
namespace Talmud.ZeiraOnTwoLevirateBonds
open Catalog

def words : List String := ["מִחְלְפָא", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "שִׁמְעוֹן.", "תַּמָּן", "הוּא", "אָמַר.", "מְיַיבֵּם", "לְאֵי", "זוּ", "שֶׁיִּרְצֶה", "וְחוֹלֵץ", "לַשְּׁנִיָיה.", "וְהָכָא", "הוּא", "אָמַר", "אָכֵין.", "אָמַר", "רִבִּי", "זְעִירָא.", "עַד", "אֲנָן", "תַּמָּן", "שְׁמָעִית", "טַעֲמָא.", "תַּמָּן", "זִיקַת", "שְׁנֵי", "יַבְּמִין", "אֵינָה", "זִיקָה", "וְזִיקָה", "נוֹפֶלֶת", "לִמְקוֹם", "זִיקָה.", "בְּרַם", "הָכָא", "זִיקַת", "יָבָם", "אֶחָד", "וְאֵין", "זִיקָה", "נוֹפֶלֶת", "לִמְקוֹם", "מַאֲמָר.", "אָמַר", "רִבִּי", "מַתַּנְיָיה.", "מַה", "אִיכְפְּלִין", "אֲחָיוֹת", "גַּבֵּי", "נָכְרִיּוֹת.", "אִין", "אַתְּ", "בָּעֵי", "מִקְשַׁיָיא", "קְשִׁיתָהּ", "עַל", "הַהִיא", "דְּרִבִּי", "זְעוּרָא", "בְשֵׁם", "רַב", "שֵׁשֶׁת.", "תַּנֵּיי", "תַּמָּן", "דִּבְרֵי", "רִבִּי", "שִׁמְעוֹן", "שְׁתֵּיהֶן", "אֲסוּרוֹת.", "מִחְלְפָא", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "שִׁמְעוֹן.", "תַּמָּן", "הוּא", "אָמַר.", "שְׁתֵּיהֶן", "אֲסוּרוֹת.", "וְהָכָא", "אַתְּ", "אָמַר.", "שְׁתֵּיהֶן", "מוּתָּרוֹת."]

def effective (single : Bool) := single
def permitsSecond (single priorDeclaration : Bool) := !effective single && !priorDeclaration

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 18).take 2 = ["רִבִּי", "זְעִירָא."]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["דְּרִבִּי", "שִׁמְעוֹן."]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 25).take 10 = ["תַּמָּן", "זִיקַת", "שְׁנֵי", "יַבְּמִין", "אֵינָה", "זִיקָה", "וְזִיקָה", "נוֹפֶלֶת", "לִמְקוֹם", "זִיקָה."] ∧
     (words.drop 35).take 10 = ["בְּרַם", "הָכָא", "זִיקַת", "יָבָם", "אֶחָד", "וְאֵין", "זִיקָה", "נוֹפֶלֶת", "לִמְקוֹם", "מַאֲמָר."]) ∧
    (permitsSecond false false ≠ permitsSecond true true ∧ (permitsSecond s m = true → s = false ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 40).take 5 = ["וְאֵין", "זִיקָה", "נוֹפֶלֶת", "לִמְקוֹם", "מַאֲמָר."]) ∧
    (permitsSecond true m ≠ permitsSecond false m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ZeiraOnTwoLevirateBonds
