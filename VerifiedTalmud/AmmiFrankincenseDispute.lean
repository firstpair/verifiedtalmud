import VerifiedTalmud.Catalog
/-! 11b:7. The text names Ammi and Isaac Nappaha without assigning either position. The two accounts diverge only for incense brought independently. Whichever sage extends the dispute, both accounts recognize it for frankincense accompanying the meal offering. -/
namespace Talmud.AmmiFrankincenseDispute
open Catalog

def words : List String := ["פליגי", "בה", "רבי", "אמי", "ורבי", "יצחק", "נפחא", "חד", "אמר", "מחלוקת", "בלבונה", "הבאה", "עם", "המנחה", "אבל", "בלבונה", "הבאה", "בפני", "עצמה", "דברי", "הכל", "קומץ", "בתחילה", "וקומץ", "בסוף", "וחד", "אמר", "כמחלוקת", "בזו", "כך", "מחלוקת", "בזו:"]

abbrev dispute (extended accompanies : Bool) := extended || accompanies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 3).take 1 = ["אמי"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 6).take 1 = ["נפחא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 0).take 7 = ["פליגי", "בה", "רבי", "אמי", "ורבי", "יצחק", "נפחא"] ∧
     (words.drop 7).take 7 = ["חד", "אמר", "מחלוקת", "בלבונה", "הבאה", "עם", "המנחה"]) ∧
    (dispute true a ≠ dispute false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 25).take 7 = ["וחד", "אמר", "כמחלוקת", "בזו", "כך", "מחלוקת", "בזו:"]) ∧
    (dispute s true = true ∧ dispute (!s) true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AmmiFrankincenseDispute
