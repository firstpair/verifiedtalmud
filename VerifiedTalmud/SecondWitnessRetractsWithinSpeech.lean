import VerifiedTalmud.Catalog
/-! 4:3:3–4. The flag marks that the second retracted within the time of speaking. Then the first may also retract and the second becomes the first. Rabbi Yose here is the Amora; the project identifies him with Rabbi Yose bar Zevida, an assumption. Count the witnesses who deny. One tradition makes only the first liable, since the testimony can stand with the rest; another exempts only the last, since testimony partly void is void. -/
namespace Talmud.SecondWitnessRetractsWithinSpeech
open Catalog

def paragraph3 : List String := ["כֵּינִי", "מַתְנִיתָה.", "כָּפַר", "אֶחָד", "וְהוֹדָה", "אֶחָד", "הַכּוֹפֵר", "חַיָיב.", "אָמַר", "רִבִּי", "יוֹסֵי.", "מַתְנִיתָה", "וְהוּא", "שֶׁיַּחֲזוֹר", "בּוֹ", "שֵׁינִי", "בְתוֹךְ", "כְּדֵי", "דִיבּוּר", "הָרִאשׁוֹן.", "שֶׁאִם", "יַחֲזוֹר", "בּוֹ", "רִאשׁוֹן", "מְקַבְּלִין", "אוֹתוֹ.", "נַעֲשֶׂה", "שֵׁינִי", "רִאשׁוֹן."]
def paragraph4 : List String := ["הָיוּ", "עֲשָׂרָה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "הָרִאשׁוֹן", "חַיָיב", "וְכולָּן", "פְּטוּרִין.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "הָאַחֲרוֹן", "פָּטוּר", "וְכוּלָּן", "חַיָיבִין.", "מָאן", "דָּמַר.", "רִאשׁוֹן", "חַיָיב", "וְכולָּן", "פְּטוּרִין.", "כְּמָאן", "דָּמַר.", "תִּתְקַיֵים", "עֵדוּת", "בַּשְּׁאָר.", "מָאן", "דָּמַר.", "אַחֲרוֹן", "פָּטוּר", "וְכוּלָּן", "חַיָיבִין.", "כְּמָאן", "דָּמַר.", "עֵדוּת", "שֶׁבָּטְלָה", "מִקְצָתָהּ", "בָּטְלָה", "כוּלָּהּ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "מַתְנִיתָה", "אָמְרָה", "כֵן.", "הָיוּ", "שְׁתֵּי", "כִיתֵּי", "עֵדִים.", "לֹא", "מַר", "אֶלָּא", "שְׁתַּיִם.", "הָא", "אַחַת", "עֵדוּת", "שֶׁבָּטְלָה", "מִקְצָתָהּ", "בָּטְלָה", "כוּלָּהּ."]

def words : List String := paragraph3 ++ paragraph4
abbrev deniersLiable (count : Nat) (oneLiable : Bool) : Nat := if oneLiable then 1 else count - 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 8).take 4 = ["אָמַר", "רִבִּי", "יוֹסֵי.", "מַתְנִיתָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 11).take 5 = ["מַתְנִיתָה", "וְהוּא", "שֶׁיַּחֲזוֹר", "בּוֹ", "שֵׁינִי"]) ∧
    (deniersLiable 2 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 34).take 3 = ["הָרִאשׁוֹן", "חַיָיב", "וְכולָּן"]) ∧
    (deniersLiable 10 true = 1 ∧ deniersLiable 10 false = 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondWitnessRetractsWithinSpeech
