import VerifiedTalmud.Catalog
/-! 42a:13–15. The first flag says all the property was written to the slave, the second that the master reserved any land at all. He goes free only with all the property and no reserved land. The first flag says the master excepted one ten-thousandth, the second that he called him “my slave”. Rabbi Shimon frees him unless a part is excepted, so the title “my slave” means one who was a slave before; Rafram applies the same reading against Rav Ashi’s answer that “my slaves” shows no intent to free. Rabbi Shimon of the mishna (Pe’a 3:8) is the Tanna Rabbi Shimon bar Yoḥai. Rafram is left unnamed because the catalog has two identical entries for him. -/
namespace Talmud.MySlavesAndTheTenThousandth
open Catalog

def paragraph13 : List String := ["רב", "אשי", "אמר", "שאני", "התם", "דקא", "קרי", "להו", "עבדיי", "א\"ל", "רפרם", "לרב", "אשי", "ודלמא", "עבדיי", "שהיו", "כבר"]
def paragraph14 : List String := ["מי", "לא", "תנן", "הכותב", "כל", "נכסיו", "לעבדו", "יצא", "לחירות", "שייר", "קרקע", "כל", "שהוא", "לא", "יצא", "לחירות", "ר'", "שמעון", "אומר", "לעולם", "הוא", "בן", "חורין", "עד", "שיאמר", "כל", "נכסי", "נתונין", "לפלוני", "עבדי", "חוץ", "מאחד", "מרבוא", "שבהן"]
def paragraph15 : List String := ["טעמא", "דאמר", "[חוץ", "מאחד", "מרבוא", "שבהן]", "הא", "לא", "אמר", "הכי", "קני", "אמאי", "והא", "עבד", "קא", "קרי", "ליה", "אלא", "עבדי", "שהיה", "כבר", "הכא", "נמי", "עבדיי", "שהיו", "כבר"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev freedByGift (allProperty reservesLand : Bool) : Bool := allProperty && !reservesLand
abbrev freedShimon (exceptsPart calledSlave : Bool) : Bool := !exceptsPart || (calledSlave && !exceptsPart)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 33).take 3 = ["ר'", "שמעון", "אומר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 6 = ["הכותב", "כל", "נכסיו", "לעבדו", "יצא", "לחירות"]) ∧
    (freedByGift true r = !r ∧ freedByGift false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 68).take 4 = ["אלא", "עבדי", "שהיה", "כבר"]) ∧
    (freedShimon false c = true ∧ freedShimon true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MySlavesAndTheTenThousandth
