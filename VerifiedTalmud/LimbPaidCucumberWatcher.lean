import VerifiedTalmud.Catalog
/-! 8:3:2. Rebbi Isaac distinguishes two kinds of loss of work. For a temporary injury, if he earned a mina a day he is paid a mina. Rebbi Isaac of the Jerusalem Talmud is the catalog’s rabbi-yitzhak. He was already paid the value of his hand or foot, so the loss of work is reckoned at what he can still earn. -/
namespace Talmud.LimbPaidCucumberWatcher
open Catalog

def words : List String := ["הלכה:", "שֶׁבֶת.", "רוֹאִין", "אוֹתוֹ", "כול׳.", "הָכָא", "אַתָּ", "מַר.", "רוֹאִין", "אוֹתוֹ", "כִּילּוּ", "שׁוֹמֵר", "קִישּׁוּאִין.", "וְהָכָא", "אַתָּ", "מַר.", "הָיָה", "עוֹשֶׂה", "מְנָה", "בַיּוֹם", "נוֹתֵן", "לוֹ", "מְנָה.", "סֶלַע", "נוֹתֵן", "לוֹ", "סֶלַע.", "אָמַר", "רִבִּי", "יִצְחָק.", "תְּרֵין", "שִׁבְתִּין", "אִינּוּן.", "הִכָּהוּ", "עַל", "יָדוֹ", "וּקְטָעָהּ", "אֵין", "רוֹאִין", "אוֹתוֹ", "כִּילּוּ", "עוֹשֶׂה", "מְנָה", "בַיּוֹם", "אֶלָּא", "רוֹאִין", "אוֹתוֹ", "כִּילּוּ", "חִיגֵּר", "יוֹשֵׁב", "וְשׁוֹמֵֵר", "קִישּׁוּאִין.", "שֶׁכְּבָר", "נָתַן", "לוֹ", "דְמֵי", "יָדוֹ", "וּדְמֵי", "רַגְלוֹ.", "שֶׁאִם", "כְּוִייוֹ", "עַל", "כַּף", "יָדוֹ", "וְצָבַת", "עַל", "כַּף", "רֹאשׁוֹ", "וְצָבָה.", "אוֹ", "שֶׁהִטִּיל", "עָלָיו", "שֶׁלֶג", "אוֹ", "צוֹנָן", "בְּמָקוֹם", "שֶׁאֵינוֹ", "נִרְאֶה.", "חַיָיב", "לְרַפּוֹתוֹ."]

abbrev idlenessRate (limbPaid : Bool) (fullWage watcherWage : Nat) : Nat := if limbPaid then watcherWage else fullWage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 27).take 3 = ["אָמַר", "רִבִּי", "יִצְחָק."]) else
  false

theorem textualCase (f w : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 16).take 7 = ["הָיָה", "עוֹשֶׂה", "מְנָה", "בַיּוֹם", "נוֹתֵן", "לוֹ", "מְנָה."]) ∧
    (idlenessRate false f w = f) := by
  refine ⟨by decide, ?_⟩
  simp [idlenessRate]

theorem consequence (f w : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 52).take 7 = ["שֶׁכְּבָר", "נָתַן", "לוֹ", "דְמֵי", "יָדוֹ", "וּדְמֵי", "רַגְלוֹ."]) ∧
    (idlenessRate true f w = w) := by
  refine ⟨by decide, ?_⟩
  simp [idlenessRate]

end Talmud.LimbPaidCucumberWatcher
