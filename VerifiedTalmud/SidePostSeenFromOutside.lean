import VerifiedTalmud.Catalog
/-! 9b:9–10. If such a post counted, the small courtyard would be permitted. Rabba is taken as Rabba bar Naḥmani. When the walls of the small courtyard run into the large one, no part of the wider wall shows from the small side. -/
namespace Talmud.SidePostSeenFromOutside
open Catalog

def paragraph9 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "נראה", "מבחוץ", "ושוה", "מבפנים", "נידון", "משום", "לחי", "אמר", "רבה", "ומותבינן", "אשמעתין", "חצר", "קטנה", "שנפרצה", "לגדולה", "גדולה", "מותרת", "וקטנה", "אסורה", "מפני", "שהיא", "כפתחה", "של", "גדולה", "ואם", "איתא", "קטנה", "נמי", "תשתרי", "בנראה", "מבחוץ", "ושוה", "מבפנים"]
def paragraph10 : List String := ["אמר", "ר'", "זירא", "בנכנסין", "כותלי", "קטנה", "לגדולה"]

def words : List String := paragraph9 ++ paragraph10
abbrev smallForbidden (fullyBreached sidePostCounts : Bool) := fullyBreached && !sidePostCounts
abbrev visibleOutside (wider wallsEnterLarge : Bool) := wider && !wallsEnterLarge

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 1).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 12).take 3 = ["אמר", "רבה", "ומותבינן"]) else
  if p = «rav-zera» then decide ((words.drop 40).take 1 = ["זירא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 20).take 9 = ["גדולה", "מותרת", "וקטנה", "אסורה", "מפני", "שהיא", "כפתחה", "של", "גדולה"]) ∧
    (smallForbidden true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 41).take 4 = ["בנכנסין", "כותלי", "קטנה", "לגדולה"]) ∧
    (visibleOutside w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SidePostSeenFromOutside
