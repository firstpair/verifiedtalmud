import VerifiedTalmud.Catalog
import VerifiedTalmud.MistakenDespair
/-! 4:8:1. Assume an effective verdict and otherwise permissible acts, with equality already on the final side. Compare alternative actions at two times. Use the continuation’s separate acquisition question following disproof of the witnesses. With the error assumed, the first claimant and the owner’s apparent abandonment are both needed for the two views to diverge. -/
namespace Talmud.BeforeAndAfterTheVerdict
open Catalog

def words : List String := ["משנה:", "שׁוֹר", "שֶׁהוּא", "יוֹצֵא", "לִיסָּקֵל", "וְהִקְדִּישׁוֹ", "בְעָלָיו", "אֵינוֹ", "מוּקְדָּשׁ", "וְאִם", "שְׁחָטוֹ", "בְּשָׂרוֹ", "אָסוּר.", "אִם", "עַד", "שֶׁלֹּא", "נִגְמַר", "דִּינוֹ", "הִקְדִּישׁוֹ", "בְעָלָיו", "מוּקְדָּשׁ", "וְאִם", "שְׁחָטוֹ", "בְּשָׂרוֹ", "מוּתָּר."]
def context4s8p2 : List String := ["הלכה:", "שׁוֹר", "שֶׁהוּא", "יוֹצֵא", "לִיסָּקֵל", "כול׳.", "תַּנֵּי.", "שׁוֹר", "שֶׁהָיָה", "יוֹצֵא", "לִיסָּקֵל", "וְנִמְצְאוּ", "עֵידָיו", "זוֹמְמִין.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "כָּל", "הַקּוֹדֵם", "בּוֹ", "זָכָה.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "יִיאוּשׁ", "טָעוּת", "הוּא.", "וְכֵן", "עֶבֶד", "הַיּוֹצֵא", "לִיהָרֵג", "וְנִמְצְאוּ", "עֵדָיו", "זוֹמְמִין.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "זָכָה", "עַצְמוֹ.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "יִיאוּשׁ", "טָעוּת", "הוּא."]


def validDedication (act verdict : Nat) := act < verdict
def permittedMeat (act verdict : Nat) := ¬ verdict ≤ act

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context4s8p2.drop 14).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context4s8p2.drop 21).take 3 = ["רֵישׁ", "לָקִישׁ", "אָמַר."]) else
  false

theorem commonCutoff (d s v : Nat) :
    ((words.drop 7).take 6 = ["אֵינוֹ", "מוּקְדָּשׁ", "וְאִם", "שְׁחָטוֹ", "בְּשָׂרוֹ", "אָסוּר."] ∧
     (words.drop 13).take 12 = ["אִם", "עַד", "שֶׁלֹּא", "נִגְמַר", "דִּינוֹ", "הִקְדִּישׁוֹ", "בְעָלָיו", "מוּקְדָּשׁ", "וְאִם", "שְׁחָטוֹ", "בְּשָׂרוֹ", "מוּתָּר."]) ∧
    ((validDedication d v ∧ ¬ permittedMeat s v) ↔ d < v ∧ v ≤ s) := by
  refine ⟨by decide, ?_⟩
  unfold validDedication permittedMeat
  omega

theorem falseTestimony (first gaveUp : Prop) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context4s8p2.drop 11).take 3 = ["וְנִמְצְאוּ", "עֵידָיו", "זוֹמְמִין."] ∧
     (words.drop 1).take 8 = ["שׁוֹר", "שֶׁהוּא", "יוֹצֵא", "לִיסָּקֵל", "וְהִקְדִּישׁוֹ", "בְעָלָיו", "אֵינוֹ", "מוּקְדָּשׁ"]) ∧
    (MistakenDespair.mistakenDespair «rabbi-yochanan-b-napacha» first gaveUp True ∧ ¬ MistakenDespair.mistakenDespair «rabbi-shimon-b-lakish» first gaveUp True ↔ first ∧ gaveUp) := by
  refine ⟨by decide, ?_⟩
  simpa using MistakenDespair.contrast first gaveUp True

end Talmud.BeforeAndAfterTheVerdict
