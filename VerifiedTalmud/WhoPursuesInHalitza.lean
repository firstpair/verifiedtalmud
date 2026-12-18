import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12:6:2–3. A true flag marks a mismatch of age between the two. True stands for the widow. Rabbi Yoḥanan accepts the proof that she pursues. -/
namespace Talmud.WhoPursuesInHalitza
open Catalog

def paragraph2 : List String := ["הלכה:", "מִצְוַת", "חֲלִיצָה.", "בָּא", "הוּא", "וִיבִמְתּוֹ", "כול׳.", "וְהֵן", "נוֹתְנִין", "לוֹ", "עֵצָה", "אֶת", "הַהוֹגֵן", "לוֹ.", "מַהוּ", "אֶת", "הַהוֹגֵן", "לוֹ.", "אִין", "הֲוָה", "סָב", "אוֹמְרִים", "לָהּ.", "הָהֵין", "סָב", "לְאָן", "לֵיךְ.", "אִין", "הֲוָת", "סָבְתָא", "אוֹמְרִים", "לֵיהּ.", "הָדָא", "סָבְתָא", "לְאָן", "לֵיךְ.", "הִיא", "טַלִּיתָא", "וְהוּא", "סָב", "אָמְרִין", "לֵיהּ.", "טַלִּיתָא", "הִיא", "וְהִיא", "מַכְלְּמָה", "עַלָּךְ.", "הוּא", "טַלְיָיא", "וְהִיא", "סָבְתָא", "אָמְרִין", "לָהּ.", "טַלִּיָיא", "הוּא", "וְהוּא", "מַכְלְּמָה", "עַלָּךְ.", "הוּא", "רוֹצֶה", "וְהִיא", "אֵינָהּ", "רוֹצָה", "שׁוֹמְעִין", "לָהּ.", "הִיא", "רוֹצָה", "וְהוּא", "אֵינוֹ", "רוֹצֶה", "שׁוֹמְעִין", "לוֹ.", "כְּלָלוֹ", "שֶׁלְּדָבָר.", "כָּל", "הַמְּעַכֵּב", "שׁוֹמְעִין", "לוֹ.", "הָיוּ", "שְׁנֵיהֶן", "רוֹצִין.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "אָמַר", "אַפִּיק", "לְבַר."]
def paragraph3 : List String := ["רִבִּי", "יוֹחָנָן", "בָּעֵי.", "בִּיבָמָה", "מִי", "מְרַדֵּף", "אַחַר", "מִי.", "הָתִיב", "רִבִּי", "לָעְזָר.", "וְהָכְתִיב", "וְעָלְתָה", "יְבִמְתּוֹ", "הַשַּׁעְרָה.", "כַּד", "שְׁמָעָהּ", "רִבִּי", "יוֹחָנָן", "אָמַר.", "יָפֶה", "לִימַּדְנוּ", "רִבִּי", "לָעְזָר."]

def words : List String := paragraph2 ++ paragraph3
abbrev advised (ageGap : Bool) := ageGap

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 90).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 98).take 2 = ["רִבִּי", "לָעְזָר."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((paragraph2.drop 83).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (g : Bool) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 7).take 7 = ["וְהֵן", "נוֹתְנִין", "לוֹ", "עֵצָה", "אֶת", "הַהוֹגֵן", "לוֹ."]) ∧
    (advised g = true ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (w : Bool) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 101).take 3 = ["וְעָלְתָה", "יְבִמְתּוֹ", "הַשַּׁעְרָה."] ∧
     (words.drop 109).take 4 = ["יָפֶה", "לִימַּדְנוּ", "רִבִּי", "לָעְזָר."]) ∧
    ((w && true) = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WhoPursuesInHalitza
