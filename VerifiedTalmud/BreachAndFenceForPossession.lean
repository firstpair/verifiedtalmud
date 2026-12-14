import VerifiedTalmud.Catalog
/-! 3:5:5. Rav counts an act that lowers the fence below ten or raises it above ten. The third flag would demand a fitting place. Shmuel does not demand it, so the act counts either way. -/
namespace Talmud.BreachAndFenceForPossession
open Catalog

def words : List String := ["רַב", "אָמַר.", "בְּפוֹחֵת", "מֵעֲשָׂרָה", "אוֹ", "מוֹסִיף", "עַל", "עֲשָׂרָה.", "שְׁמוּאֵל", "אָמַר.", "אֲפִילוּ", "פָרַץ", "מְקוֹם", "שֶׁאֵינוֹ", "רָאוּי", "לִפְרוֹץ", "וְגָדַר", "מְקוֹם", "שֶׁאֵינוֹ", "רָאוּי", "לִגְדוֹר", "הֲרֵי", "זֶה", "חֲזָקָה."]

abbrev changes (h : Nat) : Prop := h < 10 ∨ 10 < h
abbrev possession (acted fit requireFit : Bool) := acted && (fit || !requireFit)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רַב", "אָמַר."]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 6 = ["בְּפוֹחֵת", "מֵעֲשָׂרָה", "אוֹ", "מוֹסִיף", "עַל", "עֲשָׂרָה."]) ∧
    (¬ changes h ↔ h = 10) := by
  refine ⟨by decide, ?_⟩
  unfold changes
  omega

theorem consequence (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 3 = ["הֲרֵי", "זֶה", "חֲזָקָה."]) ∧
    (possession true f false = true ∧ possession true false true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BreachAndFenceForPossession
