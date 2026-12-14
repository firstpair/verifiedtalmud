import VerifiedTalmud.Catalog
/-! 3:2:1–2. The first flag records a fragment; the second that it has the shape of a hand or foot, which are worshipped. Most fragments come from sideboards and not from idols; shapes of limbs remain forbidden since such things are worshipped. The transmitter, Rabbi Yose, is not modeled. -/
namespace Talmud.FragmentsAndShapesOfHandsAndFeet
open Catalog

def paragraph1 : List String := ["משנה:", "הַמּוֹצֵא", "שִׁיבְרֵי", "כֵלִים", "הֲרֵי", "אֵילּוּ", "מֻתָּרִין.", "מָצָא", "תַבְנִית", "יָד", "אוֹ", "תַבְנִית", "רֶגֶל", "הֲרֵי", "אֵילּוּ", "אֲסוּרִין", "מִפְּנֵי", "שֶׁכַּיּוֹצֵא", "בָהֶן", "נֶעֱבָד:"]
def paragraph2 : List String := ["הלכה:", "הַמּוֹצֵא", "שִׁיבְרֵי", "כֵלִים", "כול׳.", "רִבִּי", "יוּסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מִפְּנֵי", "שֶׁרוּבָּן", "בָּאִין", "מִן", "הַדֶּלְפִקֵיוֹת.", "מֵעַתָּה", "אֲפִילוּ", "תַבְנִית", "יָד", "וְתַבְנִית", "רֶגֶל.", "שַׁנְיָיא", "הוּא.", "מִפְּנֵי", "שֶׁכְּיוֹצֵא", "בָּהֶן", "נֶעֱבָד."]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted (fragment shapeOfLimb : Bool) := fragment && !shapeOfLimb

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 5 = ["הַמּוֹצֵא", "שִׁיבְרֵי", "כֵלִים", "הֲרֵי", "אֵילּוּ"]) ∧
    (permitted true false = true ∧ permitted f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 4 = ["מִפְּנֵי", "שֶׁרוּבָּן", "בָּאִין", "מִן"]) ∧
    (permitted true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FragmentsAndShapesOfHandsAndFeet
