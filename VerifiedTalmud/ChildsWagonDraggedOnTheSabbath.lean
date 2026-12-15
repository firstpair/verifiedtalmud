import VerifiedTalmud.Catalog
/-! 2:10:1. The first flag says the object is a child’s wagon, the second that the child sits on it; such a wagon contracts midras impurity because it is made for sitting. The flag says the vessel is the child’s wagon. Rabbi Yehuda forbids dragging every vessel except the wagon, which presses the earth down rather than digging a furrow. The opposite case for the first tanna is modeled from his restriction on the wagon. The Hebrew here reads ואינה נגררת על גבי הכלים without אלא, while the English gives “but is drawn on implements”. -/
namespace Talmud.ChildsWagonDraggedOnTheSabbath
open Catalog

def words : List String := ["משנה:", "עֲגָלָה", "שֶׁל", "קָטָן", "טְמֵאָה", "מִדְרָס.", "נִיּטֶּלֶת", "בַּשַּׁבָּת", "וְאֵינָהּ", "נִגְרֶרֶת", "עַל", "גּבֵּי", "הַכֵּלִים.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "כָּל", "הַכֵּלִים", "אֵינָן", "נִגְרָרִין", "חוּץ", "מִן", "הָעֲגָלָה", "מִפְּנֵי", "שֶׁהִיא", "כוֹבֶשֶׁת:"]

abbrev seatImpure (childsWagon sitsOnIt : Bool) : Bool := childsWagon && sitsOnIt
abbrev draggable (p : Person) (isWagon : Bool) : Bool := if p = «rabbi-yehudah-b-ilai» then isWagon else !isWagon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 5 = ["עֲגָלָה", "שֶׁל", "קָטָן", "טְמֵאָה", "מִדְרָס."]) ∧
    (seatImpure a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 13 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "כָּל", "הַכֵּלִים", "אֵינָן", "נִגְרָרִין", "חוּץ", "מִן", "הָעֲגָלָה", "מִפְּנֵי", "שֶׁהִיא", "כוֹבֶשֶׁת:"]) ∧
    (draggable «rabbi-yehudah-b-ilai» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ChildsWagonDraggedOnTheSabbath
