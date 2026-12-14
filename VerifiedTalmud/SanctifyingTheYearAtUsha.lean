import VerifiedTalmud.Catalog
/-! 1:2:30–31. Rabban Shimon ben Gamliel, placed by Usha and Yavne as the second of that name, approves only the second day’s order. The paragraph gives the twenty-ninth as before its time and the thirty-second as after its lengthening, leaving the thirtieth and thirty-first. -/
namespace Talmud.SanctifyingTheYearAtUsha
open Catalog

def paragraph30 : List String := ["וּכְשֶׁקִּידְּשׁוּ", "אֶת", "הַשָּׁנָה", "בְאוּשָׁא", "בַּיּוֹם", "הָרִאשׁוֹן", "עָבַר", "רִבִּי", "יִשְׁמָעֵאל", "בֶּן", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה", "וְאָמַר", "כְדִבְרֵי", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "לֹא", "הָיִינוּ", "נוֹהֲגִין", "כֵּן", "בְּיַבְנֶה.", "בַּיּוֹם", "הַשֵּׁינִי", "עָבַר", "רִבִּי", "חֲנַנְיָה", "בֶּן", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי", "וְאָמַר", "כְּרִבִּי", "עֲקִיבָה.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "כָּךְ", "הָיִינוּ", "נוֹהֲגִין", "בְּיַבְנֶה.", "וְהָתַנֵּי.", "קִידְּשׁוּהוּ", "בָרִאשׁוֹן", "ובַשֵּׁינִי.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "חִסְדַּאי.", "אוֹתָהּ", "הַשָּׁנָה", "נִתְקַלְקְלָה.", "מָהוּ", "בָרִאשׁוֹן", "וּמָהוּ", "בַשֵּׁינִי.", "רַבָּא", "בְשֵׁם", "רַב.", "שָׁנָה", "א׳", "וְשָׁנָה", "ב׳.", "וְהָתַנֵּי", "קִידְּשׁוּהוּ", "בַיּוֹם", "הָרִאשׁוֹן", "וּבַיּוֹם", "הַשֵּׁינִי."]
def paragraph31 : List String := ["קִידְּשׁוּהוּ", "קוֹדֶם", "זְמַנּוֹ", "אוֹ", "לְאַחַר", "עִיבּוּרוֹ", "יוֹם", "אֶחָד.", "יָכוֹל", "יְהֵא", "מְקוּדָּשׁ.", "תַּלְמוּד", "לוֹמַר", "אוֹתָם.", "אוֹתָם", "אֵלֶּה", "הֵם.", "אֵין", "אֵלֶּה", "הֵן", "מוֹעֲדָיי.", "קוֹדֶם", "לִזְמַנּוֹ", "כ״ט", "יוֹם.", "לְאַחַר", "עִיבּוּרוֹ", "ל״ב", "יוֹם.", "וּמְנַיִין", "שֶׁמְעַבְּרִין", "אֶת", "הַשָּׁנָה", "עַל", "הַגָּלִיּוֹת", "שֶׁגָּלוּ", "וַאֲדַיִין", "לֹא", "הִגִּיעוּ.", "תַּלְמוּד", "לוֹמַר", "בְּנֵי", "יִשְׂרָאֵל", "מֹעֲדָי.", "עֲשֵׂה", "מוֹעֲדוֹת", "שֶׁיַּעֲשׂוּ", "כָל", "יִשְׂרָאֵל.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן.", "וְהֵן", "שֶׁהִגִּיעוּ", "לִנְהַר", "פְּרָת."]

def words : List String := paragraph30 ++ paragraph31
abbrev leader (day : Nat) : Person := if day = 1 then «rabbi-yishmael-b-yohanan-b-berokah» else «rabbi-hananya-b-rabbi-yosei-hagelili»
abbrev followed (day : Nat) : Person := if day = 1 then «rabbi-yohanan-b-nuri» else «rabbi-akiva»
abbrev practiceAtYavneh (day : Nat) : Bool := decide (day = 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 7).take 7 = ["רִבִּי", "יִשְׁמָעֵאל", "בֶּן", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 15).take 5 = ["כְדִבְרֵי", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי."]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 20).take 5 = ["אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]) else
  if p = «rabbi-hananya-b-rabbi-yosei-hagelili» then decide ((words.drop 33).take 6 = ["רִבִּי", "חֲנַנְיָה", "בֶּן", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 40).take 2 = ["כְּרִבִּי", "עֲקִיבָה."]) else
  if p = «rav-zera» then decide ((words.drop 55).take 3 = ["רִבִּי", "זְעִירָא", "בְשֵׁם"]) else
  if p = «rav-chisda» then decide ((words.drop 58).take 2 = ["רַב", "חִסְדַּאי."]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 129).take 5 = ["אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-hananya-b-rabbi-yosei-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 30).take 10 = ["בַּיּוֹם", "הַשֵּׁינִי", "עָבַר", "רִבִּי", "חֲנַנְיָה", "בֶּן", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי", "וְאָמַר"]) ∧
    (leader 1 = «rabbi-yishmael-b-yohanan-b-berokah» ∧ followed 1 = «rabbi-yohanan-b-nuri» ∧ leader 2 = «rabbi-hananya-b-rabbi-yosei-hagelili» ∧ followed 2 = «rabbi-akiva» ∧ practiceAtYavneh 2 = true ∧ practiceAtYavneh 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e l : Nat) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-hananya-b-rabbi-yosei-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 80).take 7 = ["קִידְּשׁוּהוּ", "קוֹדֶם", "זְמַנּוֹ", "אוֹ", "לְאַחַר", "עִיבּוּרוֹ", "יוֹם"]) ∧
    (e = 29 → l = 32 → e < 30 ∧ 31 < l ∧ l - e = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SanctifyingTheYearAtUsha
