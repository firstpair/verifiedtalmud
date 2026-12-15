import VerifiedTalmud.Catalog
/-! 25a:17–18. If one says the mother is a peace offering and its offspring a burnt offering, the offspring is still a peace offering, so the reservation did not hold. Rabbi Elazar is taken to be Rabbi Elazar ben Pedat. The first flag is that a different status was reserved; the second that the reservation holds. The objection rests on a faulty text: Rav told the reciter to teach “the mother is a peace offering”. Rav Tavla is taken to be the catalog's Rabbi Tavla. The first flag is Rav's corrected version; the second the old text. -/
namespace Talmud.OffspringOfAPeaceOffering
open Catalog

def paragraph17 : List String := ["מותיב", "רבי", "אלעזר", "היא", "שלמים", "וולדה", "עולה", "הרי", "זה", "ולד", "שלמים", "ואי", "סלקא", "דעתך", "שיירו", "משוייר", "הרי", "זה", "ולד", "שלמים", "הרי", "זו", "שלמים", "בעי", "מיתנא"]
def paragraph18 : List String := ["אמר", "רב", "טבלא", "בר", "מינה", "דההיא", "הא", "אמר", "רב", "לתנא", "תני", "הרי", "זו", "שלמים"]

def words : List String := paragraph17 ++ paragraph18
abbrev offspringIsShelamim (reserved holds : Bool) : Bool := !(reserved && holds)
abbrev readsMother (ravVersion oldText : Bool) : Bool := ravVersion || !oldText

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-tavla» then decide ((words.drop 26).take 2 = ["רב", "טבלא"]) else
  if p = «rav» then decide ((words.drop 26).take 1 = ["רב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-tavla» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["הרי", "זה", "ולד", "שלמים"]) ∧
    (offspringIsShelamim r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-tavla» = true ∧
     inPassage «rav» = true ∧
     (words.drop 35).take 4 = ["תני", "הרי", "זו", "שלמים"]) ∧
    (readsMother true o = true ∧ readsMother false true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OffspringOfAPeaceOffering
