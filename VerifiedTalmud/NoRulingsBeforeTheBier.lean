import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:1:25–26. The precedents of Rabbi Yoḥanan asking Rabbi Yannai at the bier of Rabbi Shimon ben Yehotzadak, and Rabbi Yirmeya asking Rabbi Zeira at the bier of Rabbi Shmuel bar Rav Yitzḥak, are explained as cases where the bier was far off. Rabbi Shimon ben Yotzadak is taken as the catalog’s ben Yehotzadak. A bearer is held up from the commandment only if he wears a sandal and its strap breaks; going without removes the risk. -/
namespace Talmud.NoRulingsBeforeTheBier
open Catalog

def paragraph25 : List String := ["רִבִּי", "יוֹנָה", "רִבִּי", "יוֹסֵי", "גְלִילִיָּא", "בְשֵׁם", "רִבִּי", "יָסָא", "בָּר", "חֲנִינָא", "אֵין", "שׁוֹאֲלִין", "הֲלָכָה", "לִפְנֵי", "מִיטָּתוֹ", "שֶׁל", "מֵת.", "וְהָא", "רִבִּי", "יוֹחָנָן", "שָׁאַל", "לְרִבִּי", "יַנַּאי", "קוֹמֵי", "עַרְסֵיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹצָדָק", "הִקְדִּישׁ", "עוֹלָתוֹ", "לְבֶדֶק", "הַבַּיִת", "וַהֲוָּה", "מְגִיב", "לֵיהּ.", "נֵימַר", "כַּד", "הֲוָה", "רָחִיק", "אוֹ", "כַד", "הֲווּן", "מַסְקִין", "לֵיהּ", "לְסִדְרָה.", "וְהָא", "רִבִּי", "יִרְמְיָה", "שָׁאַל", "לְרִבִּי", "זְעִירָא", "קוֹמֵי", "עַרְסֵיהּ", "דְּרִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "נֵימַר", "כַּד", "הֲוָה", "רָחִיק", "הֲוָה", "מְגִיב", "לֵיהּ.", "כַּד", "הֲוָה", "קָרִיב", "לָא", "הֲוָה", "מְגִיב", "לֵיהּ."]
def paragraph26 : List String := ["תַּנִּי", "הַכַּתָּפִים", "אֲסוּרִין", "בִּנְעִילַת", "הַסַּנְדָּל", "שֶׁמָּא", "יִפְסוֹק", "סַנְדָּלוֹ", "שֶׁל", "אֶחָד", "מֵהֶן", "וְנִמְצָא", "מִתְעַכֵּב", "מִן", "הַמִּצְוָה."]

def words : List String := paragraph25 ++ paragraph26
abbrev mayAsk (beforeBier far : Bool) := !beforeBier || far
abbrev delayed (wearsSandal strapBreaks : Bool) := wearsSandal && strapBreaks

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 1).take 1 = ["יוֹנָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 2 = ["יוֹחָנָן", "שָׁאַל"]) else
  if p = «rabbi-yannai» then decide ((words.drop 22).take 1 = ["יַנַּאי"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 26).take 3 = ["שִׁמְעוֹן", "בֶּן", "יוֹצָדָק"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 48).take 2 = ["יִרְמְיָה", "שָׁאַל"]) else
  if p = «rav-zera» then decide ((words.drop 51).take 1 = ["זְעִירָא"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 55).take 3 = ["שְׁמוּאֵל", "בַּר", "רַב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((paragraph25.drop 2).take 3 = ["רִבִּי", "יוֹסֵי", "גְלִילִיָּא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((paragraph25.drop 6).take 4 = ["רִבִּי", "יָסָא", "בָּר", "חֲנִינָא"]) else
  false

theorem textualCase (f : Bool) :
    (participant «rabbi-yose-hagelili» = true ∧
     participant «rabbi-yose-b-chanina» = true) ∧
    ((inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 10).take 6 = ["אֵין", "שׁוֹאֲלִין", "הֲלָכָה", "לִפְנֵי", "מִיטָּתוֹ", "שֶׁל"]) ∧
    (mayAsk true f = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s b : Bool) :
    (participant «rabbi-yose-hagelili» = true ∧
     participant «rabbi-yose-b-chanina» = true) ∧
    ((inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 74).take 10 = ["הַכַּתָּפִים", "אֲסוּרִין", "בִּנְעִילַת", "הַסַּנְדָּל", "שֶׁמָּא", "יִפְסוֹק", "סַנְדָּלוֹ", "שֶׁל", "אֶחָד", "מֵהֶן"]) ∧
    ((delayed s b = true ↔ (s = true ∧ b = true)) ∧ delayed false b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.NoRulingsBeforeTheBier
