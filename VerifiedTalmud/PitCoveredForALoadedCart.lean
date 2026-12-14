import VerifiedTalmud.Catalog
/-! 5:7:4–5. The first flag marks a cover that would hold a cart loaded with stones, the second that an animal fell in. The first flag marks a fall into the pit, the second a fall forward. Into the pit is exempt either way, and outside it only the fall backward is liable. The English translation emends these rulings; this follows the printed Hebrew. -/
namespace Talmud.PitCoveredForALoadedCart
open Catalog

def paragraph4 : List String := ["כִּיסָּהוּ", "כָּרָאוּי.", "עַד", "הֵיכָן", "כִּיסָּהוּ.", "יָיבֹא", "כַּיי", "דְּתַנִּינָן", "תַּמָּן.", "כְּדֵי", "שֶׁתְּהֵא", "עֲגָלָה", "מֲהַלֶּכֶת", "טְעוּנָה", "אֲבָנִים."]
def paragraph5 : List String := ["אָמַר", "רִבִּי", "יַנַּאי.", "לְתוֹכוֹ", "בֵּין", "שֶׁלְּפָנָיו", "בֵּין", "שֶׁלַּאֲחַרָיו", "פָּטוּר.", "חוּצָה", "לוֹ", "לְפָנָיו", "פָּטוּר", "לְאַחֲרָיו", "חַיָיב."]

def words : List String := paragraph4 ++ paragraph5
abbrev ownerLiable (coveredProperly animalFell : Bool) := !coveredProperly && animalFell
abbrev liableAsPrinted (intoPit forward : Bool) := !intoPit && !forward

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 15).take 3 = ["אָמַר", "רִבִּי", "יַנַּאי."]) else
  false

theorem textualCase (c f : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 5 = ["כִּיסָּהוּ", "כָּרָאוּי.", "עַד", "הֵיכָן", "כִּיסָּהוּ."]) ∧
    (ownerLiable c f = true ↔ (c = false ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 24).take 6 = ["חוּצָה", "לוֹ", "לְפָנָיו", "פָּטוּר", "לְאַחֲרָיו", "חַיָיב."]) ∧
    (liableAsPrinted true f = false ∧ (liableAsPrinted false f = true ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PitCoveredForALoadedCart
