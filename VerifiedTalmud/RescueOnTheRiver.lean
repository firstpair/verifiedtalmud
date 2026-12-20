import VerifiedTalmud.Catalog
import VerifiedTalmud.HoneyCompensation
import VerifiedTalmud.RiverRenunciation
/-! 10:5:1. Apply the earlier alternative-payment model for rescue. With the rescuer’s animal worth one hundred, an express bargain pays that value even though the animal saved was worth two hundred. Without it only wages are due. Compare actual rescue with the other animal escaping by itself, under the express bargain. Hold the rescuer’s loss fixed at one maneh. In the follow-up dispute assume the owner cries out. The two presumptions about despair cannot then both hold in the river model. This leaves the payment test and the ownership issue distinct. -/
namespace Talmud.RescueOnTheRiver
open Catalog

def words : List String := ["משנה:", "שָׁטַף", "נָהָר", "חֲמוֹרוֹ", "וַחֲמוֹר", "חֲבֵירוֹ", "שֶׁלּוֹ", "יָפֶה", "מְנָה", "וְשֶׁל", "חֲבֵירוֹ", "מָאתַיִם", "הִנִּיחַ", "אֶת", "שֶׁלֹּוֹ", "וְהִצִּיל", "אֶת", "שֶׁל", "חֲבֵירוֹ", "אֵין", "לוֹ", "אֶלָּא", "שְׂכָרוֹ.", "אִם", "אָמַר", "אַצִּיל", "אֶת", "שֶׁלָּךְ", "וְאַתָּה", "נוֹתֵן", "לִי", "דְמֵי", "שֶׁלִּי", "חַיָיב", "לִיתֵּן", "לוֹ."]
def context10s5p2 : List String := ["הלכה:", "שָׁטַף", "נָהָר", "אֶת", "חֲמוֹרוֹ", "כול׳.", "תַּנֵּי.", "הִנִּיחַ", "שֶׁלֹּוֹ", "לְהַצִּיל", "שֶׁלַּחֲבֵירוֹ", "וְעָלָה", "שֶׁלַּחֲבֵירוֹ", "מֵאֵילָיו", "אֵין", "נִזְקַק", "לוֹ", "כְּלוּם.", "אֶלָּא", "הִנִּיחַ", "שֶׁלֹּוֹ", "לְהַצִּיל", "שֶׁלַּחֲבֵירוֹ", "וְעָלָה", "שֶׁלּוֹ", "מֵאֵילָיו.", "מָהוּ", "דְיֵימַר", "לוֹ.", "נִתְיָיאַשְׁתִּי.", "נִישְׁמְעִינָהּ", "מֵהֲדָא.", "שָׁטַף", "נָהָר", "חֲמוֹרוֹ", "וְהָיָה", "צָוַוח", "וְאוֹמֵר.", "לֹא", "נִתְיָיאַשְׁתִּי.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "כָּל", "זְמַן", "שֶׁצָּוַוח", "לֹא", "נִתְיָיאַשׁ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "חֲזָקָה", "מְיָיאֵשׁ", "הוּא."]


def award (successful stipulated : Bool) (wage loss : Nat) :=
  if successful then (if stipulated then loss else wage) else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context10s5p2.drop 40).take 3 = ["רֵישׁ", "לָקִישׁ", "אָמַר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context10s5p2.drop 48).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  false

theorem agreedValue (c : Bool) (w : Nat) :
    ((words.drop 6).take 6 = ["שֶׁלּוֹ", "יָפֶה", "מְנָה", "וְשֶׁל", "חֲבֵירוֹ", "מָאתַיִם"] ∧
     (words.drop 19).take 4 = ["אֵין", "לוֹ", "אֶלָּא", "שְׂכָרוֹ."] ∧
     (words.drop 28).take 8 = ["וְאַתָּה", "נוֹתֵן", "לִי", "דְמֵי", "שֶׁלִּי", "חַיָיב", "לִיתֵּן", "לוֹ."]) ∧
    (HoneyCompensation.honeyCompensation w 100 (award true c w 100) (c = true) ∧ (award true c w 100 = 200 ↔ c = false ∧ w = 200)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [award, HoneyCompensation.honeyCompensation]

theorem causalRescue (s : Bool) :
    ((context10s5p2.drop 11).take 7 = ["וְעָלָה", "שֶׁלַּחֲבֵירוֹ", "מֵאֵילָיו", "אֵין", "נִזְקַק", "לוֹ", "כְּלוּם."] ∧
     (words.drop 12).take 7 = ["הִנִּיחַ", "אֶת", "שֶׁלֹּוֹ", "וְהִצִּיל", "אֶת", "שֶׁל", "חֲבֵירוֹ"]) ∧
    (award s true 0 100 = 100 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem ownershipQuestion (d : Prop) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 3 = ["הִנִּיחַ", "אֶת", "שֶׁלֹּוֹ"]) ∧
    (¬ (RiverRenunciation.riverRenunciation «rabbi-shimon-b-lakish» True d ∧ RiverRenunciation.riverRenunciation «rabbi-yochanan-b-napacha» True d)) := by
  refine ⟨by decide, ?_⟩
  rw [RiverRenunciation.contrast]
  simp

end Talmud.RescueOnTheRiver
