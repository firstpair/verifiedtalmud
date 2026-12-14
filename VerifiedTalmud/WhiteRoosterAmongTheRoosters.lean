import VerifiedTalmud.Catalog
/-! 14a:6–8. The first flag marks that he asked for a white rooster, the second that the white rooster is sold among others. Rabbi Yona, citing Rabbi Zeira and Rav Zevid: if he asks for a white rooster, it may not be sold to him. With the flags as above: when the gentile asks for any rooster, Rabbi Yehuda allows a white one only among other roosters, not by itself. The first Tanna’s stricter view is not modeled. -/
namespace Talmud.WhiteRoosterAmongTheRoosters
open Catalog

def paragraph6 : List String := ["ותרנגול", "לבן:", "א\"ר", "יונה", "א\"ר", "זירא", "אמר", "רב", "זביד", "ואיכא", "דמתני", "אמר", "ר'", "יונה", "אמר", "ר'", "זירא", "תרנגול", "למי", "מותר", "למכור", "לו", "תרנגול", "לבן", "תרנגול", "לבן", "למי", "אסור", "למכור", "לו", "תרנגול", "לבן"]
def paragraph7 : List String := ["תנן", "רבי", "יהודה", "אומר", "מוכר", "הוא", "לו", "תרנגול", "לבן", "בין", "התרנגולין", "היכי", "דמי", "אילימא", "דקאמר", "תרנגול", "לבן", "למי", "תרנגול", "לבן", "למי", "אפילו", "בין", "התרנגולין", "נמי", "לא"]
def paragraph8 : List String := ["אלא", "לאו", "דקא", "אמר", "תרנגול", "למי", "תרנגול", "למי", "ואפילו", "הכי", "לרבי", "יהודה", "בין", "התרנגולין", "אין", "בפני", "עצמו", "לא", "ולת\"ק", "אפילו", "בין", "התרנגולין", "נמי", "לא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev maySell (askedWhite amongOthers : Bool) := !askedWhite && amongOthers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 11).take 4 = ["אמר", "ר'", "יונה", "אמר"]) else
  if p = «rav-zera» then decide ((words.drop 14).take 4 = ["אמר", "ר'", "זירא", "תרנגול"]) else
  if p = «rav-zevid» then decide ((words.drop 6).take 3 = ["אמר", "רב", "זביד"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 4 = ["רבי", "יהודה", "אומר", "מוכר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 8 = ["תרנגול", "לבן", "למי", "אסור", "למכור", "לו", "תרנגול", "לבן"]) ∧
    (maySell true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 68).take 8 = ["לרבי", "יהודה", "בין", "התרנגולין", "אין", "בפני", "עצמו", "לא"]) ∧
    (maySell false true = true ∧ maySell false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhiteRoosterAmongTheRoosters
