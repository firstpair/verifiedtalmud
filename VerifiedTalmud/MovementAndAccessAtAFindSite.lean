import VerifiedTalmud.Catalog
import VerifiedTalmud.FoundInNewWall
/-! 2:4:3. Read the risk of removal as a reason to intervene even where cover would ordinarily suggest leaving a vessel alone. Compare this reading with the unqualified cover test. Carry over the ordinary new-wall midpoint rule as a baseline and let a clear direction of access decide the two special cases. The old wall has its own origin presumption. -/
namespace Talmud.MovementAndAccessAtAFindSite
open Catalog

def words : List String := ["תַּנֵּי.", "מָצָא", "בָּאַשְׁפָּה", "חַיָיב", "לְהַכְרִיז.", "שֶׁדֶּרֶךְ", "הָאַשְׁפָּה", "לְהִיטַּלְטֵל.", "מָצָא", "בַגַּל", "וּבְכוֹתֶל", "יָשָׁן", "הֲרֵי", "אֵילּוּ", "שֶׁלּוֹ.", "שֶׁאֲנִי", "אוֹמֵר.", "שֶׁלֶּאֱמוֹרִיִים", "הָיוּ.", "תַּנֵּי.", "מָצָא", "בֵין", "פַּסִּים", "לַפַּסִּים.", "מִן", "הָאֲגָף", "וְלִפְנִים", "כְּלִפְנִים.", "מִן", "הָאֲגָף", "וּלְחוּץ", "כִּלְחוּץ.", "אִם", "הָיָה", "מְפוּלָּשׁ", "לִפְנִים", "אֲפִילוּ", "מֵחֶצְיוֹ", "וּלְחוּץ", "הֲרֵי", "אֵילּוּ", "שֶׁלְּבַעַל", "הַבַּיִת.", "אִם", "הָיָה", "מְפוּלָּשׁ", "לְחוּץ", "אֲפִילוּ", "מֵחֶצְיוֹ", "וְלִפְנִים", "הֲרֵי", "אֵילּוּ", "שֶׁלְּמוֹצָאֵיהֶן."]
def context2s4p1 : List String := ["משנה:", "מָצָא", "אַחַר", "הַגַּפָּה", "אוֹ", "אַחַר", "הַגָּדֵר", "גּוֹזָלוֹת", "מְקוּשָּׁרִין", "אוֹ", "בִשְׁבִילִין", "שֶׁבַּשָּׂדוֹת", "הֲרֵי", "זֶה", "לֹא", "יִגַּע", "בָּהֶן.", "מָצָא", "כֶּלִי", "בָּאֲשָׁפוֹת", "אִם", "מְכוּסֶּה", "לֹא", "יִגַּע", "בּוֹ", "וְאִם", "מְגוּלֶּה", "נוֹטֵל", "וּמַכְרִיז.", "מָצָא", "בַגַּל", "וּבְכוֹתֶל", "יָשָׁן", "הֲרֵי", "אֵילּוּ", "שֶׁלּוֹ.", "מָצָא", "בְכוֹתֶל", "חָדָשׁ", "מֵחֶצְיוֹ", "וּלְחוּץ", "שֶׁלּוֹ", "מֵחֶצְיוֹ", "וְלִפְנִים", "שֶׁל", "בַּעַל", "הַבַּיִת.", "אִם", "הָיָה", "מַשְׂכִּירוֹ", "לַאֲחֵרִים", "אֲפִילוּ", "בְתוֹךְ", "הַבַּיִת", "הֲרֵי", "אֵילּוּ", "שֶׁלּוֹ."]


inductive Access where
  | unmarked | inward | outward
  deriving DecidableEq
def keeps (outerSide : Bool) : Access → Bool
  | .unmarked => FoundInNewWall.finderKeeps5389 outerSide
  | .inward => false
  | .outward => true
def publish (covered shifting : Bool) := !covered || shifting

theorem refuseHeap (c s : Bool) :
    ((context2s4p1.drop 17).take 8 = ["מָצָא", "כֶּלִי", "בָּאֲשָׁפוֹת", "אִם", "מְכוּסֶּה", "לֹא", "יִגַּע", "בּוֹ"] ∧
     (words.drop 1).take 7 = ["מָצָא", "בָּאַשְׁפָּה", "חַיָיב", "לְהַכְרִיז.", "שֶׁדֶּרֶךְ", "הָאַשְׁפָּה", "לְהִיטַּלְטֵל."]) ∧
    (publish c s ≠ publish c false ↔ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem openingDirection (b : Bool) (a : Access) :
    ((context2s4p1.drop 36).take 6 = ["מָצָא", "בְכוֹתֶל", "חָדָשׁ", "מֵחֶצְיוֹ", "וּלְחוּץ", "שֶׁלּוֹ"] ∧
     (words.drop 32).take 11 = ["אִם", "הָיָה", "מְפוּלָּשׁ", "לִפְנִים", "אֲפִילוּ", "מֵחֶצְיוֹ", "וּלְחוּץ", "הֲרֵי", "אֵילּוּ", "שֶׁלְּבַעַל", "הַבַּיִת."] ∧
     (words.drop 43).take 10 = ["אִם", "הָיָה", "מְפוּלָּשׁ", "לְחוּץ", "אֲפִילוּ", "מֵחֶצְיוֹ", "וְלִפְנִים", "הֲרֵי", "אֵילּוּ", "שֶׁלְּמוֹצָאֵיהֶן."]) ∧
    (keeps b a ≠ keeps b .unmarked ↔ (a = .inward ∧ b = true) ∨ (a = .outward ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.MovementAndAccessAtAFindSite
