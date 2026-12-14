import VerifiedTalmud.Catalog
/-! 7:2:3–4. Rabbi La cites the verse about standing grain for the first view, which is modeled as accepting either kind of work. He requires work with hands, feet and body together. -/
namespace Talmud.WorkerEatsWithHandsAndFeet
open Catalog

def paragraph3 : List String := ["הָיָה", "עוֹשֶׂה", "בְיָדָיו", "אֲבָל", "לֹא", "בְרַגְלָיו.", "אָמַר", "רִבִּי", "לָא.", "כְּתִיב", "כִּי", "תָבֹא", "בְקָמַת", "רֵעֶיךָ", "וגו׳.", "תַּנֵּי.", "בְּיָדָיו", "אוֹ", "אוֹגֵד", "בְּרַגְלָיו", "מְקַמֵּץ", "אֲפִילוּ", "עַל", "כְּתֵיפוֹ", "טוֹעֵן."]
def paragraph4 : List String := ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "יוּדָה", "אוֹמֵר", "עַד", "שֶׁיַּעֲשֶׂה", "בְיָדָיו", "וְרַגְלָיו", "וְגוּפוֹ.", "יָצָא", "עוֹשֶׂה", "בְיָדָיו", "אֲבָל", "לֹא", "בְרַגְלָיו.", "בְּרַגְלָיו", "אֲבָל", "לֹא", "בְגוּפוֹ."]

def words : List String := paragraph3 ++ paragraph4
abbrev firstView (hands feet : Bool) := hands || feet
abbrev eats (hands feet body : Bool) := hands && feet && body

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 7).take 2 = ["רִבִּי", "לָא."]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 25).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "יוּדָה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 6 = ["הָיָה", "עוֹשֶׂה", "בְיָדָיו", "אֲבָל", "לֹא", "בְרַגְלָיו."]) ∧
    (firstView true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (h f b : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 31).take 5 = ["עַד", "שֶׁיַּעֲשֶׂה", "בְיָדָיו", "וְרַגְלָיו", "וְגוּפוֹ."]) ∧
    (eats h f b = true ↔ h = true ∧ f = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> cases b <;> decide

end Talmud.WorkerEatsWithHandsAndFeet
