import VerifiedTalmud.Catalog
/-! 6:2:1. Apply the same stated rule to either party and hold the other party’s behavior fixed. A change of terms matters separately only absent withdrawal. Use Rav’s permission for either side and Yoḥanan’s permission for workers. Fix a party that withdraws. The cost rule applies in the stated comparison, independently of whether that party could withdraw. -/
namespace Talmud.RightAndCostOfWithdrawal
open Catalog

def words : List String := ["משנה:", "הַשּׂוֹכֵר", "אֶת", "הָאוּמָּנִין", "וְחָזְּרוּ", "בָהֶן", "יָדָן", "לַתַּחְתּוֹנָה.", "אִם", "בַּעַל", "הַבַּיִת", "חוֹזֵר", "בּוֹ", "יָדוֹ", "לַתַּחְתּוֹנָה.", "כָּל", "הַמְשַׁנֶּה", "יָדוֹ", "לַתַּחְתּוֹנָה", "וְכָל", "הַחוֹזֵר", "בּוֹ", "יָדוֹ", "לַהַתַּחְתּוֹנָה."]
def context6s2p2 : List String := ["הלכה:", "הַשּׂוֹכֵר", "אֶת", "הָאוּמָּנִין", "כול׳.", "רַב", "אָמַר.", "כִּי", "לִי", "בְנֵי", "יִשְׂרָאֵל", "עֲבָדִים.", "אֵין", "יִשְׂרָאֵל", "קוֹנִין", "זֶה", "אֶת", "זֶה.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "עֶבֶד", "עִבְרִי", "הִיא", "מַתְנִיתָא.", "עַל", "דַּעְתֵּיהּ", "דְּרַב.", "בֵּין", "פּוֹעֵל", "בֵּין", "בַּעַל", "הַבַּיִת", "יָכוֹל", "לַחֲזוֹר", "בּוֹ.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן.", "פּוֹעֵל", "יָכוֹל", "לַחֲזוֹר", "בּוֹ", "וְלֹא", "בַעַל", "הַבַּיִת."]


def disadvantage (changes backsOut : Bool) := changes || backsOut
def permitted (both employer : Bool) := both || !employer

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context6s2p2.drop 5).take 2 = ["רַב", "אָמַר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context6s2p2.drop 18).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem partyAtFault (w : Bool) :
    ((words.drop 1).take 7 = ["הַשּׂוֹכֵר", "אֶת", "הָאוּמָּנִין", "וְחָזְּרוּ", "בָהֶן", "יָדָן", "לַתַּחְתּוֹנָה."] ∧
     (words.drop 8).take 7 = ["אִם", "בַּעַל", "הַבַּיִת", "חוֹזֵר", "בּוֹ", "יָדוֹ", "לַתַּחְתּוֹנָה."] ∧
     (words.drop 15).take 4 = ["כָּל", "הַמְשַׁנֶּה", "יָדוֹ", "לַתַּחְתּוֹנָה"]) ∧
    (disadvantage true w ≠ disadvantage false w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem rightToLeave (c e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 5 = ["וְכָל", "הַחוֹזֵר", "בּוֹ", "יָדוֹ", "לַהַתַּחְתּוֹנָה."]) ∧
    (disadvantage c true = true ∧ (permitted true e ≠ permitted false e ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.RightAndCostOfWithdrawal
