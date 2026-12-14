import VerifiedTalmud.Catalog
/-! 1:4:2–3. a and b are two possible counts of terms. Rebbi Mani, a name with no matching catalog entry and not modeled, says he is counted stringently, as if the basket were full of citrons, then pomegranates and smaller fruits; the larger count always holds. The flags mark a vow “all my days” and a vow for a numbered term. One who gave hope of an end to his naziriteship is not permitted to shave yearly; one who vowed for a hundred or two hundred years is not a lifelong nazirite. -/
namespace Talmud.HopeForTheEndOfNaziriteship
open Catalog

def paragraph2 : List String := ["הלכה:", "הָאוֹמֵר.", "הֲרֵי", "עָלַי", "נְזִירוּת", "כול׳.", "אָמַר", "רִבִּי", "מַנִּי.", "מְטִילִין", "אוֹתוֹ", "לְחוֹמָרִין.", "כַּתְּחִילָּה", "רוֹאִין", "אוֹתָהּ", "כְּאִילּוּ", "מְלֵיאָה", "אֶתְרוֹגִין.", "וְאַחַר", "כָּךְ", "רִמּוֹנִים.", "וְאַחַר", "כָּךְ", "אֱגוֹזִים.", "וְאַחַר", "כָּךְ", "פונדקרין.", "וְאַחַר", "כָּךְ", "פִּילְפְּלִין.", "וְאַחַר", "כָּךְ", "שׁוּמְשְׁמִין.", "וְאַחַר", "כָּךְ", "חַרְדָּל."]
def paragraph3 : List String := ["רִבִּי", "יוֹסֵי", "בֵּרִבִּי", "בּוּן", "בְּשֵׁם", "רַב.", "הַנּוֹתֵן", "תִּקְוָה", "לִנְזִירוּתוֹ", "אֵין", "מַתִירִין", "אוֹתוֹ", "לְגַלֵּחַ.", "וְתַנֵּי", "כֵן.", "הֲרֵינִי", "נָזִיר", "כָּל", "יָמַיי.", "הֲרֵי", "אֲנִי", "נְזִיר", "עוֹלָם", "מֵאָה", "שָׁנָה", "וּמָאתַיִים", "שָׁנָה.", "אֵין", "זֶה", "נְזִיר", "עוֹלָם."]

def words : List String := paragraph2 ++ paragraph3
abbrev stringentTerms (a b : Nat) : Nat := max a b
abbrev lifelong (allMyDays numberedYears : Bool) := allMyDays && !numberedYears

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 36).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּרִבִּי", "בּוּן"]) else
  if p = «rav» then decide ((words.drop 40).take 2 = ["בְּשֵׁם", "רַב."]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 3 = ["מְטִילִין", "אוֹתוֹ", "לְחוֹמָרִין."]) ∧
    (a ≤ stringentTerms a b ∧ b ≤ stringentTerms a b) := by
  refine ⟨by decide, ?_⟩
  exact ⟨Nat.le_max_left a b, Nat.le_max_right a b⟩

theorem consequence (n : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rav» = true ∧
     (words.drop 42).take 7 = ["הַנּוֹתֵן", "תִּקְוָה", "לִנְזִירוּתוֹ", "אֵין", "מַתִירִין", "אוֹתוֹ", "לְגַלֵּחַ."]) ∧
    (lifelong true true = false ∧ lifelong true false = true ∧ lifelong false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.HopeForTheEndOfNaziriteship
