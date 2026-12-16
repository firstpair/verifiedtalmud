import VerifiedTalmud.Catalog
/-! 10:3:1. Kehat appears through the descendants named in the comparison. Count the four ordinary modes separately, including both hands. Keep a downward-opening belt distinct from carrying between belt and garment. The exemption concerns liability under this list alone. -/
namespace Talmud.TheShoulderAndTheBackOfTheHand
open Catalog

def words : List String := ["משנה:", "הַמּוֹצִיא", "בֵּין", "בִּימִינוֹ", "בֵּין", "בִּשְׂמֹאלוֹ", "בְּתוֹךְ", "חֵיקוֹ", "אוֹ", "עַל", "כְּתֵיפוֹ", "חַיָיב", "שֶׁכֵּן", "מַשָּׂא", "בְנֵי", "קְהָת.", "לְאַחַר", "יָדוֹ", "בְּרַגְלוֹ", "וּבְפִיו", "בְּמַרְפְּקוֹ", "בְּאָזְנוֹ", "וּבִשְׂעָרוֹ", "וּבַאֲפוּנְדָּתוֹ", "וּפִיהָ", "לְמַטָּה", "בֵּין", "אֲפּוּנְדָּתוֹ", "לַחֲלוּקוֹ", "וּבִשְׂפַת", "חֲלוּקוֹ", "בְּמִנְעָלוֹ", "וּבְסַנְדָּלוֹ", "פָּטוּר", "שֶׁלֹּא", "הוֹצִיא", "כְּדֶרֶךְ", "הַמּוֹצִיאִין:"]

inductive Mode1183 where
  | right | left | bosom | shoulder | back | foot | mouth | elbow | ear | hair | inverted | between | seam | shoe | sandal
  deriving DecidableEq
open Mode1183
abbrev usual1183 := [right,left,bosom,shoulder]
abbrev unusual1183 := [back,foot,mouth,elbow,ear,hair,inverted,between,seam,shoe,sandal]

def inPassage (p : Person) : Bool :=
  if p = «kehat» then decide ((words.drop 15).take 1 = ["קְהָת."]) else
  false

theorem textualCase  :
    (inPassage «kehat» = true ∧
     (words.drop 1).take 15 = ["הַמּוֹצִיא", "בֵּין", "בִּימִינוֹ", "בֵּין", "בִּשְׂמֹאלוֹ", "בְּתוֹךְ", "חֵיקוֹ", "אוֹ", "עַל", "כְּתֵיפוֹ", "חַיָיב", "שֶׁכֵּן", "מַשָּׂא", "בְנֵי", "קְהָת."]) ∧
    (right ∈ usual1183 ∧ left ∈ usual1183 ∧ shoulder ∈ usual1183 ∧ back ∉ usual1183) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Mode1183) :
    (inPassage «kehat» = true ∧
     (words.drop 16).take 22 = ["לְאַחַר", "יָדוֹ", "בְּרַגְלוֹ", "וּבְפִיו", "בְּמַרְפְּקוֹ", "בְּאָזְנוֹ", "וּבִשְׂעָרוֹ", "וּבַאֲפוּנְדָּתוֹ", "וּפִיהָ", "לְמַטָּה", "בֵּין", "אֲפּוּנְדָּתוֹ", "לַחֲלוּקוֹ", "וּבִשְׂפַת", "חֲלוּקוֹ", "בְּמִנְעָלוֹ", "וּבְסַנְדָּלוֹ", "פָּטוּר", "שֶׁלֹּא", "הוֹצִיא", "כְּדֶרֶךְ", "הַמּוֹצִיאִין:"]) ∧
    (m ∈ usual1183 ↔ m ∉ unusual1183) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheShoulderAndTheBackOfTheHand
