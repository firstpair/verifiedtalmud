import VerifiedTalmud.Catalog
/-! 52a:12, 52a:17. After Abaye and Rava clarify the unit, Rabbi Ami’s distinction makes the origin informative. For a worn coin now worth one dinar the shekel origin permits keeping it, unlike a sela origin. In the discussion of Rav Huna and Rabbi Ami, distinguish greater loss from greater remaining value. The two proposed strict readings exclude one another and both leave equality outside their wording. -/
namespace Talmud.AQuarterShekelAndAWornSela
open Catalog

def paragraph12 : List String := ["למה", "ליה", "למתלייה", "לדינר", "בשקל", "מלתא", "אגב", "אורחיה", "קמ\"ל", "דאיכא", "דינר", "דאתי", "משקל"]
def paragraph17 : List String := ["מיתיבי"]
def context52ap11 : List String := ["אמר", "אביי", "מאי", "רובע", "דקתני", "נמי", "רובע", "שקל", "אמר", "רבא", "דיקא", "נמי", "דקא", "תני", "רובע", "ולא", "קתני", "רביע", "ש\"מ"]
def context52ap13 : List String := ["מסייע", "ליה", "לר'", "אמי", "דא\"ר", "אמי", "דינר", "הבא", "משקל", "מותר", "לקיימו", "דינר", "הבא", "מסלע", "אסור", "לקיימו:"]
def context52ap16 : List String := ["יתר", "על", "כן", "מאי", "אמר", "רב", "הונא", "פחות", "מכן", "יקוץ", "יתר", "על", "כן", "יקוץ", "רבי", "אמי", "אמר", "פחות", "מכן", "יקוץ", "יתר", "על", "כן", "יקיים"]
def context52bp1 : List String := ["יתר", "על", "כן", "מוכרה", "בשויה", "מאי", "לאו", "שפחתה", "יותר", "מכדי", "אונאתה", "לא", "יתירה", "דאכתי", "לא", "פחתה", "בכדי", "אונאתה", "מוכרה", "בשויה"]
def words : List String := paragraph12 ++ paragraph17

def keepAsDinar (fromShekel : Bool) (remaining : Nat) := fromShekel = true ∧ remaining = 1
def objection (loss threshold : Nat) := threshold < loss
def reply (loss threshold : Nat) := loss < threshold

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context52ap11.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context52ap11.drop 8).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-ammi» then decide ((context52ap13.drop 5).take 4 = ["אמי", "דינר", "הבא", "משקל"]) else
  if p = «rav-huna» then decide ((context52ap16.drop 4).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem origin (n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 0).take 5 = ["למה", "ליה", "למתלייה", "לדינר", "בשקל"] ∧
     (words.drop 9).take 4 = ["דאיכא", "דינר", "דאתי", "משקל"]) ∧
    ((keepAsDinar true n ∧ ¬ keepAsDinar false n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [keepAsDinar]

theorem greater (loss limit : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (context52bp1.drop 5).take 6 = ["מאי", "לאו", "שפחתה", "יותר", "מכדי", "אונאתה"] ∧
     (context52bp1.drop 11).take 7 = ["לא", "יתירה", "דאכתי", "לא", "פחתה", "בכדי", "אונאתה"] ∧
     (words.drop 13).take 1 = ["מיתיבי"]) ∧
    (¬ (objection loss limit ∧ reply loss limit) ∧ ((¬ objection loss limit ∧ ¬ reply loss limit) ↔ loss = limit)) := by
  refine ⟨by decide, ?_⟩
  unfold objection reply
  omega

end Talmud.AQuarterShekelAndAWornSela
