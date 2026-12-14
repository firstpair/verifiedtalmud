import VerifiedTalmud.Catalog
/-! 36b:2–3. A true flag marks what the verse calls an evil thing. A sin offering slaughtered in the south is not in that class. The Gemara resolves the contradiction by positing two tannaim. Rabbi Abba’s remark follows. -/
namespace Talmud.SinOfferingInSouth
open Catalog

def paragraph2 : List String := ["והתניא", "רבי", "יהודה", "אומר", "יכול", "חטאת", "ששחטה", "בדרום", "יהא", "חייב", "ת\"ל", "(דברים", "יז", "א)", "\"לא", "תזבח", "לה'", "אלהיך", "שור", "ושה", "וגו'", "כל", "דבר", "רע\"", "על", "דבר", "רע", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "על", "חטאת", "ששחטה", "בדרום", "תרי", "תנאי", "אליבא", "דרבי", "יהודה"]
def paragraph3 : List String := ["אמר", "רבי", "אבא", "ומודה", "רבי", "יהודה", "שחוזר", "וקובעו", "לפיגול"]

def words : List String := paragraph2 ++ paragraph3
abbrev liable (evilThing : Bool) := evilThing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-abba» then decide ((words.drop 41).take 3 = ["אמר", "רבי", "אבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 24).take 12 = ["על", "דבר", "רע", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "על", "חטאת", "ששחטה", "בדרום"]) ∧
    (liable e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 36).take 5 = ["תרי", "תנאי", "אליבא", "דרבי", "יהודה"]) ∧
    (t = 2 → t - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SinOfferingInSouth
