import VerifiedTalmud.Catalog
/-! 9:5:1–2. Restrict to the listed interim ties, and take the distinct household shares as teruma for the priestly house and tithe for the Levitical house. Intersect the two claims. No mixed pair retains either, whichever way it is read. Index the reasons separately. The betrothed woman has not entered the household. Return and youth exclude respectively one awaiting levirate marriage and one who is pregnant. -/
namespace Talmud.HouseholdStatusBeforeMarriage
open Catalog

def paragraph1 : List String := ["משנה:", "בַּת", "יִשְׂרָאֵל", "מְאוֹרֶסֶת", "לְכֹהֵן", "מְעוּבֶּרֶת", "מִכֹּהֵן", "שׁוֹמֶרֶת", "יָבָם", "לְכֹהֶן.", "וְכֵן", "בַּת", "כֹּהֵן", "לְיִשְׂרָאֵל", "לֹא", "תֹאכַל", "בַּתְּרוּמָה.", "בַּת", "יִשְׂרָאֵל", "מְאוֹרֶסֶת", "לְלֵוִי", "מְעוּבֶּרֶת", "מִלֵּוִי", "שׁוֹמֶרֶת", "יָבָם", "לְלֵוִי", "וְכֵן", "בַּת", "לֵוִי", "לְיִשְׂרָאֵל", "לֹא", "תֹאכַל", "בַּמַּעֲשֵׂר.", "בַּת", "לֵוִי", "מְאוֹרֶסֶת", "לְכֹהֵן", "מְעוּבֶּרֶת", "מִכֹּהֵן", "שׁוֹמֶרֶת", "יָבָם", "לְכֹהֶן", "וְכֵן", "בַּת", "כֹּהֵן", "לְלֵוִי", "לֹא", "יֹאכְלוּ", "לֹא", "בַתְּרוּמָה", "וְלֹא", "בַמַּעֲשֵׂר."]
def paragraph2 : List String := ["הלכה:", "בַּת", "יִשְׂרָאֵל", "מְאוֹרֶסֶת", "לְכֹהֵן.", "כָּל", "טָהוֹר", "בְּבֵיתְךָ", "יֹאכֲלֶנּוּ.", "וְלֵית", "הִיא", "גַו", "בֵּייתֵהּ.", "מִכֹּהֵן.", "לִילִיד", "בַּית.", "אֵין", "בֵּין", "יְלִיד", "בַּיִת.", "לְשׁוֹמֶרֶת", "יָבָם", "לְכֹהֶן.", "כָּל", "טָהוֹר", "בְּבֵיתְךָ", "יֹאכֲלֶנּוּ.", "וְלֵית", "הוּא", "גַו", "בֵּייתֵהּ.", "וְכֵן", "בַּת", "כֹּהֵן", "לְיִשְׂרָאֵל.", "וּבַת", "כֹהֵן", "כִּי", "תִהְיֶה", "לְאִישׁ", "זָר.", "מְעוּבֶּרֶת", "מִיִּשְׂרָאֵל", "שׁוֹמֶרֶת", "יָבָם", "לְיִשְׂרָאֵל.", "וְשָׁבָה", "אֶל", "בֵּית", "אָבִיהָ", "פְּרָט", "לְשׁוֹמֶרֶת", "יָבָם.", "בִּנְעוּרֶיהָ.", "פְּרָט", "לִמְעוּבֶּרֶת."]

def words : List String := paragraph1 ++ paragraph2
inductive House where
  | israel | levi | priest
  deriving DecidableEq
inductive Tie where
  | betrothal | pregnancy | waiting
  deriving DecidableEq
def ownRights : House → Bool × Bool
  | .israel => (false,false)
  | .levi => (false,true)
  | .priest => (true,false)
def interim (birth other : House) :=
  ((ownRights birth).1 && (ownRights other).1,
   (ownRights birth).2 && (ownRights other).2)
def ground : Tie → Nat
  | .betrothal => 0
  | .pregnancy => 1
  | .waiting => 2

theorem textualCase (a b : House) :
    ((words.drop 1).take 4 = ["בַּת", "יִשְׂרָאֵל", "מְאוֹרֶסֶת", "לְכֹהֵן"] ∧
     (words.drop 17).take 4 = ["בַּת", "יִשְׂרָאֵל", "מְאוֹרֶסֶת", "לְלֵוִי"] ∧
     (words.drop 33).take 4 = ["בַּת", "לֵוִי", "מְאוֹרֶסֶת", "לְכֹהֵן"] ∧
     (words.drop 46).take 6 = ["לֹא", "יֹאכְלוּ", "לֹא", "בַתְּרוּמָה", "וְלֹא", "בַמַּעֲשֵׂר."]) ∧
    (a ≠ b → interim a b = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t : Tie) :
    ((words.drop 61).take 4 = ["וְלֵית", "הִיא", "גַו", "בֵּייתֵהּ."] ∧
     (words.drop 98).take 7 = ["וְשָׁבָה", "אֶל", "בֵּית", "אָבִיהָ", "פְּרָט", "לְשׁוֹמֶרֶת", "יָבָם."] ∧
     (words.drop 105).take 3 = ["בִּנְעוּרֶיהָ.", "פְּרָט", "לִמְעוּבֶּרֶת."]) ∧
    (ground .waiting ≠ ground .pregnancy ∧ (ground t = 0 ↔ t = .betrothal)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HouseholdStatusBeforeMarriage
