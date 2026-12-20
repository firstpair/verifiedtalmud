import VerifiedTalmud.Catalog
/-! 10b:1, 10b:3–4, 10b:5. Under Rava’s proposed wine wording compare failure of a personal act with the animal remaining down. A personal act and spontaneous rising are sufficient alternatives for standing. After the objection from Rabbi Yehuda distinguish whether the object of the vow works at all from the condition. If reference to meat is insufficient even a cow remaining down cannot trigger naziriteship. In the hypothetical concession allow meat as the object. Still, for a cow that rose by itself, the reading concerned with remaining down gives the same negative answer as the school’s own rejection of meat. -/
namespace Talmud.DidHeMakeTheCowStand
open Catalog

def paragraph1 : List String := ["ואמר", "הריני", "נזיר", "מיין", "אם", "לא", "עמדה", "ועמדה", "מאליה", "בית", "שמאי", "סברי", "תורפיה", "דהאי", "גברא", "משום", "אוקמה", "בידיה", "הוא", "והא", "לא", "אוקמה", "ובית", "הלל", "סברי", "משום", "דרביעא", "הוא", "והא", "קמת"]
def paragraph3 : List String := ["אלא", "כגון", "דאמר", "הריני", "נזיר", "מבשרה", "אם", "לא", "עמדה", "ועמדה", "מאליה", "בית", "שמאי", "סברי", "תורפיה", "דההוא", "גברא", "משום", "אוקמה", "בידיה", "הוא", "והא", "לא", "אוקמה", "ובית", "הלל", "סברי", "תורפיה", "דהאי", "גברא", "משום", "דרביעא", "והא", "קמת"]
def paragraph4 : List String := ["וב\"ה", "סברי", "אי", "לא", "קמת", "הוי", "נזיר", "והאמרי", "מבשרה", "לא", "הוי", "נזיר"]
def paragraph5 : List String := ["לטעמייהו", "דב\"ש", "קאמרי", "לדידן", "אפי'", "לא", "קמת", "נמי", "לא", "הוי", "נזיר", "לדידכו", "דאמריתו", "הוי", "נזיר", "אודו", "לן", "מיהת", "דתורפיה", "דהדין", "גברא", "משום", "דרביעא", "והא", "קמת", "ובית", "שמאי", "לאו", "תורפיה", "דהאי", "גברא", "משום", "אוקמה", "בידיה", "הוא", "והא", "לא", "אוקמה:"]
def context10ap8 : List String := ["אמר", "רבא", "מי", "קתני", "אם", "עמדה", "מאליה", "אלא", "אמר", "רבא", "כגון", "שהיתה", "פרה", "רבוצה", "לפניו", "ואמר", "הרי", "עלי", "קרבן", "בשלמא", "פרה", "בת", "קרבן", "היא", "אלא", "דלת", "בת", "קרבן", "היא", "אלא", "אמר", "רבא", "כגון", "שהיתה", "פרה", "רבוצה", "לפניו"]
def context10bp2 : List String := ["אי", "הכי", "אימא", "סיפא", "אמר", "רבי", "יהודה", "אף", "כשאמרו", "בית", "שמאי", "לא", "אמרו", "אלא", "באומר", "הרי", "הן", "עלי", "קרבן", "פרה", "מי", "קא", "מתפיס", "בה", "מידי"]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph4 ++ paragraph5

def triggered (personal heRaised roseAlone : Bool) :=
  if personal then !heRaised else !(heRaised || roseAlone)
def meatVow (acceptsMeat personal heRaised roseAlone : Bool) :=
  acceptsMeat && triggered personal heRaised roseAlone

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context10ap8.drop 7).take 8 = ["אלא", "אמר", "רבא", "כגון", "שהיתה", "פרה", "רבוצה", "לפניו"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context10bp2.drop 4).take 3 = ["אמר", "רבי", "יהודה"]) else
  false

theorem standing (h a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["משום", "אוקמה", "בידיה", "הוא", "והא", "לא", "אוקמה"] ∧
     (words.drop 25).take 5 = ["משום", "דרביעא", "הוא", "והא", "קמת"]) ∧
    (triggered true h a ≠ triggered false h a ↔ h = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem meat (p h a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context10bp2.drop 13).take 6 = ["אלא", "באומר", "הרי", "הן", "עלי", "קרבן"] ∧
     (words.drop 33).take 6 = ["הריני", "נזיר", "מבשרה", "אם", "לא", "עמדה"] ∧
     (words.drop 71).take 5 = ["והאמרי", "מבשרה", "לא", "הוי", "נזיר"]) ∧
    (meatVow false p h a = false ∧ meatVow true p false false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> cases a <;> decide

theorem concession (permit : Bool) :
    ((words.drop 76).take 3 = ["לטעמייהו", "דב\"ש", "קאמרי"] ∧
     (words.drop 110).take 4 = ["הוא", "והא", "לא", "אוקמה:"]) ∧
    (meatVow permit false false true = false ∧ meatVow true true false true = true) := by
  refine ⟨by decide, ?_⟩
  cases permit <;> decide

end Talmud.DidHeMakeTheCowStand
