import VerifiedTalmud.Catalog
/-! 92b:1. Use the one-way reach discussed by Rabba, Rabbi Zeira and Rabba bar Rav Ḥanan with Abaye present. The first coordinate marks the effect on seeds and the second that on vines, assuming the forbidden sowing took place. Put the vines in one courtyard and propose planting the other. Only the influence of the existing vines on the proposed planting is needed for the initial permission. -/
namespace Talmud.TheVinesAcrossTheBreach
open Catalog

def words : List String := ["גפנים", "מותרין", "גפנים", "בקטנה", "מותר", "לזרוע", "את", "הגדולה"]
def context92ap12 : List String := ["יתיב", "רבה", "ורבי", "זירא", "ורבה", "בר", "רב", "חנן", "ויתיב", "אביי", "גבייהו", "ויתבי", "וקאמרי", "שמע", "מינה", "ממתניתין", "דיורי", "גדולה", "בקטנה", "ואין", "דיורי", "קטנה", "בגדולה"]
def context92ap13 : List String := ["כיצד", "גפנים", "בגדולה", "אסור", "לזרוע", "את", "הקטנה", "ואם", "זרע", "זרעין", "אסורין"]


def reaches (originLarge targetLarge : Bool) := originLarge || !targetLarge
def cropStatus (vineLarge : Bool) :=
  (reaches vineLarge (!vineLarge),reaches (!vineLarge) vineLarge)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context92ap12.drop 0).take 2 = ["יתיב", "רבה"]) else
  if p = «rav-zera» then decide ((context92ap12.drop 2).take 2 = ["ורבי", "זירא"]) else
  if p = «rabbah-b-rav-chanan» then decide ((context92ap12.drop 4).take 4 = ["ורבה", "בר", "רב", "חנן"]) else
  if p = «abaye» then decide ((context92ap12.drop 9).take 1 = ["אביי"]) else
  false

theorem largeToSmall :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «abaye» = true ∧
     (context92ap13.drop 1).take 6 = ["גפנים", "בגדולה", "אסור", "לזרוע", "את", "הקטנה"] ∧
     (words.drop 0).take 2 = ["גפנים", "מותרין"]) ∧
    (cropStatus true = (true,false) ∧ reaches true false ≠ reaches false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem permission (large : Bool) :
    ((context92ap13.drop 1).take 6 = ["גפנים", "בגדולה", "אסור", "לזרוע", "את", "הקטנה"] ∧
     (words.drop 2).take 6 = ["גפנים", "בקטנה", "מותר", "לזרוע", "את", "הגדולה"]) ∧
    (reaches large (!large) = false ↔ large = false) := by
  refine ⟨by decide, ?_⟩
  cases large <;> decide

end Talmud.TheVinesAcrossTheBreach
