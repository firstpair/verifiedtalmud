import VerifiedTalmud.Catalog
/-! 11:7:2. Compare an unrestricted orphan exclusion with the reported limitation to a minor who exercised refusal. Other grounds are left aside. For a full loss of the specified gift, a prior holding sufficient to cover it equals the remainder plus the loss, with no other transfer assumed. -/
namespace Talmud.OrphanRefusalScope
open Catalog

def words : List String := ["הלכה:", "הַיְּתוֹמָה", "וְהַשְּׁנִיָיה", "וְהָאַיְילוֹנִית", "כול׳.", "נִיחָא", "שְׁנִיָיה", "אַיְילוֹנִית.", "יְתוֹמָה.", "וִיתוֹמָה", "אֵין", "לָהּ", "כְּתוּבָּה.", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "תִּיפְתָּר", "בִּיתוֹמָה", "שֶׁמֵּיאֵינָה.", "רִבִּי", "אַייבוֹ", "בַּר", "נַגָּרִי", "רִבִּי", "אִימִי.", "כְּשֵׁם", "שֶׁקָּנְסוּ", "בָהּ", "כָּךְ", "קָנְסוּ", "בוֹ.", "לֵיי", "דֶא", "מִילָּה.", "שֶׁאִם", "קִידְּשָהּ", "בְּלִיטְרָא", "שֶׁלְּזָהָב", "שֶׁהוּא", "מְאַבֵּד", "אֶת", "הַכֹּל."]

def excluded (orphan refused : Bool) := orphan && refused

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 13).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 15).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (orphan refused : Bool) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["וִיתוֹמָה", "אֵין", "לָהּ", "כְּתוּבָּה."] ∧
     (words.drop 20).take 3 = ["תִּיפְתָּר", "בִּיתוֹמָה", "שֶׁמֵּיאֵינָה."]) ∧
    (excluded orphan refused ≠ orphan ↔ orphan = true ∧ refused = false) := by
  refine ⟨by decide, ?_⟩
  cases orphan <;> cases refused <;> decide

theorem consequence (gift held : Nat) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 6 = ["כְּשֵׁם", "שֶׁקָּנְסוּ", "בָהּ", "כָּךְ", "קָנְסוּ", "בוֹ."] ∧
     (words.drop 42).take 4 = ["שֶׁהוּא", "מְאַבֵּד", "אֶת", "הַכֹּל."]) ∧
    (gift ≤ held → held - gift + gift = held ∧ (held - gift = 0 ↔ held = gift)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OrphanRefusalScope
