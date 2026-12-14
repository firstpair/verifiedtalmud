import VerifiedTalmud.Catalog
/-! 4b:3–5. The flags mark that the object was uprooted from one domain and that it came to rest in another. Rabbi Akiva resolved that what is held by the air is as if placed; liability still needs both acts. The flags are as before. Rabbi Akiva may waive only placing, not uprooting, so Rav Yosef says the mishna follows Rabbi. -/
namespace Talmud.ObjectCaughtInTheAir
open Catalog

def paragraph3 : List String := ["הא", "לא", "קשיא", "בתר", "דאיבעי", "הדר", "איפשיטא", "ליה", "דסבר", "ר\"ע", "קלוטה", "כמי", "שהונחה", "דמיא"]
def paragraph4 : List String := ["ודילמא", "הנחה", "הוא", "דלא", "בעיא", "הא", "עקירה", "בעיא"]
def paragraph5 : List String := ["אלא", "אמר", "רב", "יוסף", "הא", "מני", "רבי", "היא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev liable (uprooted placed : Bool) : Bool := uprooted && placed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 8).take 2 = ["דסבר", "ר\"ע"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 22).take 4 = ["אלא", "אמר", "רב", "יוסף"]) else
  if p = «rabi» then decide ((words.drop 27).take 3 = ["מני", "רבי", "היא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 10).take 4 = ["קלוטה", "כמי", "שהונחה", "דמיא"]) ∧
    (liable true true = true ∧ liable u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 14).take 8 = ["ודילמא", "הנחה", "הוא", "דלא", "בעיא", "הא", "עקירה", "בעיא"]) ∧
    (liable false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ObjectCaughtInTheAir
