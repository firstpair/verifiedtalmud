import VerifiedTalmud.Catalog
/-! 100a:18–19. Compare only symmetric claims, both uncertain or both certain. Apply the Torah oath exception before the division rule. Under the two symmetric claim types the oath is the only common bar in this model. -/
namespace Talmud.SumkhosOathPriority
open Catalog

def paragraph18 : List String := ["בשלמא", "לרבא", "דאמר", "כי", "אמר", "סומכוס", "שמא", "ושמא", "אבל", "ברי", "וברי", "לא", "אמר", "מש\"ה", "ישבע", "אלא", "לרבה", "בר", "רב", "הונא", "דאמר", "אין", "אמר", "סומכוס", "אפילו", "ברי", "וברי", "אמאי", "ישבע", "מוכר", "יחלוקו", "מיבעי", "ליה"]
def paragraph19 : List String := ["מודה", "סומכוס", "היכא", "דאיכא", "שבועה", "דאורייתא", "כדבעינן", "למימר", "לקמן:"]

def words : List String := paragraph18 ++ paragraph19
abbrev divide (reader : Person) (bothCertain biblicalOath : Bool) := !biblicalOath && (!bothCertain || decide (reader = «rabbah-b-rav-huna»))

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["לרבא"]) else
  if p = «sumkhos» then decide ((words.drop 5).take 1 = ["סומכוס"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 16).take 1 = ["לרבה"]) else
  false

theorem textualCase (certain oath : Bool) :
    (inPassage «rava» = true ∧
     inPassage «sumkhos» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 6).take 7 = ["שמא", "ושמא", "אבל", "ברי", "וברי", "לא", "אמר"] ∧
     (words.drop 24).take 3 = ["אפילו", "ברי", "וברי"]) ∧
    (divide «rava» certain oath ≠ divide «rabbah-b-rav-huna» certain oath ↔ certain = true ∧ oath = false) := by
  refine ⟨by decide, ?_⟩
  cases certain <;> cases oath <;> decide

theorem consequence (c o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «sumkhos» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 33).take 6 = ["מודה", "סומכוס", "היכא", "דאיכא", "שבועה", "דאורייתא"]) ∧
    ((divide «rava» c o = false ∧ divide «rabbah-b-rav-huna» c o = false) ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

end Talmud.SumkhosOathPriority
