import VerifiedTalmud.Catalog
/-! 49a:10–11. Each son is counted one generation after his father. The flag marks a son. A daughter’s son declined the duty, and he is not in the catalog. -/
namespace Talmud.FathersLoveSonsLove
open Catalog

def paragraph10 : List String := ["רב", "הונא", "אשכח", "תומרתא", "דחינוניתא", "שקלה", "כרכה", "בסודריה", "אתא", "רבה", "בריה", "א\"ל", "מורחינא", "ריחא", "דחינוניתא", "א\"ל", "בני", "טהרה", "יש", "בך", "יהבה", "ניהליה", "אדהכי", "אתא", "אבא", "בריה", "שקלה", "יהבה", "ניהליה", "א\"ל", "בני", "שמחת", "את", "לבי", "והקהיתה", "את", "שיני", "היינו", "דאמרי", "אינשי", "רחמי", "דאבא", "אבני", "רחמי", "דבני", "אבני", "דהוו", "ליה"]
def paragraph11 : List String := ["רב", "אחא", "בר", "יעקב", "איטפל", "ביה", "ברב", "יעקב", "בר", "ברתיה", "כי", "גדל", "א\"ל", "אשקיין", "מיא", "אמר", "לו", "לאו", "בריך", "אנא", "והיינו", "דאמרי", "אינשי", "רבי", "רבי", "בר", "ברתך", "אנא"]

def words : List String := paragraph10 ++ paragraph11
abbrev honorDue (ownSon : Bool) := ownSon

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 2 = ["רב", "הונא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 9).take 2 = ["רבה", "בריה"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 48).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (f s g : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 8).take 3 = ["אתא", "רבה", "בריה"] ∧
     (words.drop 23).take 3 = ["אתא", "אבא", "בריה"]) ∧
    (s = f + 1 → g = s + 1 → g = f + 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 73).take 3 = ["בר", "ברתך", "אנא"]) ∧
    (honorDue false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FathersLoveSonsLove
