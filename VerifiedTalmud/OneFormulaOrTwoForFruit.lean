import VerifiedTalmud.Catalog
import VerifiedTalmud.FigScope
/-! 11:6:1. Assume the same set of fruits is mentioned in each of two alternative acts. Apply the partial confirmation rule symmetrically, and require both fruits for complete dissolution. The repeated formula supplies the two-vow baseline. For the disputed abbreviated addition reuse the two grammatical tests under Yishmael and Akiva. Assume that confirmation names figs alone. -/
namespace Talmud.OneFormulaOrTwoForFruit
open Catalog

def words : List String := ["משנה:", "אָמְרָה", "קוֹנָם", "תְּאֵינִים", "וַעֲנָבִים", "אֵילּוּ", "שֶׁאֵינִי", "טוֹעֶמֶת", "קִיֵים", "לַתְּאֵינִים", "כּוּלּוֹ", "קִיֵים.", "הֵיפֵר", "עַל", "הַתְּאֵינִים", "אֵינוֹ", "מוּפָר", "עַד", "שֶׁיָּפֵר", "אַף", "לָעֲנָבִים.", "אָמְרָה", "קוֹנָם", "תְּאֵינִים", "שֶׁאֵינִי", "טוֹעֶמֶת", "וָעֲנָבִים", "שֶׁאֵינִי", "טוֹעֶמֶת", "הֲרֵי", "אֵילּוּ", "שְׁנֵי", "נְדָרִים."]
def context11s6p2 : List String := ["הלכה:", "אִית", "תַּנָּיֵי", "תַנֵּי.", "יְקִימֶינּוּ", "מִמֶּינּוּ.", "וִיפִירֶנּוּ", "מִמֶּינּוּ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "יְקִימֶינּוּ", "כּוּלּוֹ.", "יְפִירֶנּוּ", "כּוּלּוֹ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "יְקִימֶינּוּ", "מִמֶּינּוּ.", "וִיפִירֶנּוּ", "כּוּלּוֹ.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "יְקִימֶנּוּ", "כּוּלּוֹ.", "וִיפִירֶנּוּ", "מִמֶּינוּ.", "מַתְנִיתָא", "כְּמָאן", "דְּאָמַר.", "יְקִימֶינּוּ", "מִמֶּינּוּ.", "וִיפִרֶנּוּ", "כּוּלּוֹ.", "דְּתַנֵּי", "קִיֵים", "לַתְּאֵינִים", "קִיֵים", "לְכוּלּוֹ.", "הֵפֵר", "לַתְּאֵינִים", "אֵינוֹ", "מוּפָר", "עַד", "שֶׁיָּפֵר", "אַף", "לָעֲנָבִים.", "אָמְרָה.", "קוֹנָם", "תְּאֵינָה", "שֶׁאֵינִי", "טוֹעֶמֶת", "וְעוֹד", "עֲנַב.", "תַּפְלוּגְתָא", "דְּרִבִּי", "יִשְׁמָעֵאל", "וְרִבִּי", "עֲקִיבָה.", "דְּרִבִּי", "יִשְׁמָעֵאל", "אוֹמֵר.", "אַחַר", "הַנֵּדֶר.", "וְרִבִּי", "עֲקִיבָה", "אוֹמֵר.", "אַחַר", "הָאִיסָּר."]


def bothBound (unified figs grapes : Bool) := if unified then figs || grapes else figs && grapes
def bothReleased (figs grapes : Bool) := figs && grapes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context11s6p2.drop 61).take 5 = ["דְּרִבִּי", "יִשְׁמָעֵאל", "אוֹמֵר.", "אַחַר", "הַנֵּדֶר."]) else
  if p = «rabbi-akiva» then decide ((context11s6p2.drop 66).take 5 = ["וְרִבִּי", "עֲקִיבָה", "אוֹמֵר.", "אַחַר", "הָאִיסָּר."]) else
  false

theorem asymmetry (f g : Bool) :
    ((words.drop 8).take 4 = ["קִיֵים", "לַתְּאֵינִים", "כּוּלּוֹ", "קִיֵים."] ∧
     (words.drop 12).take 9 = ["הֵיפֵר", "עַל", "הַתְּאֵינִים", "אֵינוֹ", "מוּפָר", "עַד", "שֶׁיָּפֵר", "אַף", "לָעֲנָבִים."]) ∧
    (bothBound true f g ≠ bothReleased f g ↔ f ≠ g) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases g <;> decide

theorem grammaticalTests (v b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 12 = ["אָמְרָה", "קוֹנָם", "תְּאֵינִים", "שֶׁאֵינִי", "טוֹעֶמֶת", "וָעֲנָבִים", "שֶׁאֵינִי", "טוֹעֶמֶת", "הֲרֵי", "אֵילּוּ", "שְׁנֵי", "נְדָרִים."]) ∧
    (bothBound false true false = false ∧ (bothBound v true false ≠ bothBound b true false ↔ ¬ (FigScope.figScope «rabbi-yishmael-b-elisha» (v = true) (b = true) ↔ FigScope.figScope «rabbi-akiva» (v = true) (b = true)))) := by
  refine ⟨by decide, ?_⟩
  rw [show «rabbi-akiva» = Person.akiva from rfl, FigScope.intersection]
  cases v <;> cases b <;> decide

end Talmud.OneFormulaOrTwoForFruit
