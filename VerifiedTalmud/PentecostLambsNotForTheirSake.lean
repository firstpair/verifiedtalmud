import VerifiedTalmud.Catalog
/-! 28b:2–3. The first flag marks slaughter not for the offering’s sake, the second that it is Shabbat. The blood is sprinkled and the meat eaten even so; Rabbi Zeira uses this to say the husband could avoid a loss to the Sanctuary. The flags are as before. On Shabbat the blood is not sprinkled, since the meat cannot be eaten that day. -/
namespace Talmud.PentecostLambsNotForTheirSake
open Catalog

def paragraph2 : List String := ["מתקיף", "לה", "רבי", "זירא", "ואמאי", "לזרוק", "דמן", "שלא", "לשמן", "ויתיר", "בשר", "באכילה", "מי", "לא", "תניא", "כבשי", "עצרת", "ששחטן", "שלא", "לשמן", "או", "ששחטן", "לפני", "זמנן", "או", "לאחר", "זמנן", "הדם", "יזרק", "והבשר", "יאכל"]
def paragraph3 : List String := ["ואם", "היתה", "שבת", "לא", "יזרק", "ואם", "זרק", "הורצה", "להקטיר", "אימורין", "לערב"]

def words : List String := paragraph2 ++ paragraph3
abbrev sprinkleBlood (improperIntent onShabbat : Bool) : Bool := !onShabbat

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רבי", "זירא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 27).take 4 = ["הדם", "יזרק", "והבשר", "יאכל"]) ∧
    (sprinkleBlood i false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 31).take 5 = ["ואם", "היתה", "שבת", "לא", "יזרק"]) ∧
    (sprinkleBlood i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.PentecostLambsNotForTheirSake
