import VerifiedTalmud.Catalog
/-! 24b:1–2. The first flag marks something she needs, the second that it is for her offering. He transfers only what she needs. The first flag marks savings from her dough, the second a gift given on condition that her husband has no right to it. Either way it is hers. -/
namespace Talmud.TransferForWhatSheNeeds
open Catalog

def paragraph1 : List String := ["רבא", "אמר", "אפי'", "תימא", "רבנן", "כי", "מקני", "לה", "נמי", "במלתא", "דצריכא", "לה", "במילתא", "דלא", "צריכא", "לה", "לא", "מקני", "לה:"]
def paragraph2 : List String := ["אם", "שלה", "היתה", "בהמתה", "חטאת", "תמות", "ועולה", "תקרב:", "היא", "מנא", "לה", "האמרת", "מה", "שקנתה", "אשה", "קנה", "בעלה", "אמר", "רב", "פפא", "שקמצתה", "מעיסתה", "איבעית", "אימא", "דאקני", "לה", "אחר", "ואמר", "לה", "ע\"מ", "שאין", "לבעליך", "רשות", "בהן:"]

def words : List String := paragraph1 ++ paragraph2
abbrev transfers (needed forOffering : Bool) : Bool := needed && forOffering
abbrev ownsAnimal (savedFromDough giftExcludingHusband : Bool) : Bool := savedFromDough || giftExcludingHusband

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rav-pappa» then decide ((words.drop 36).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 12).take 7 = ["במילתא", "דלא", "צריכא", "לה", "לא", "מקני", "לה:"]) ∧
    (transfers false o = false ∧ transfers true true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 36).take 5 = ["אמר", "רב", "פפא", "שקמצתה", "מעיסתה"]) ∧
    (ownsAnimal true g = true ∧ ownsAnimal false true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TransferForWhatSheNeeds
