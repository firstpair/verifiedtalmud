import VerifiedTalmud.Catalog
/-! 11a:10–12. The flags say whether people ordinarily keep away from the item and whether Shabbat’s stringency is involved. Rabbi Yehuda decrees where people do not keep away. The flag says people ordinarily keep away. On Shabbat they keep away because of its stringency, so there is nothing to decree. -/
namespace Talmud.OilTubeAndTheStringencyOfShabbat
open Catalog

def paragraph10 : List String := ["וכל", "היכא", "דלא", "בדיל", "מיניה", "מי", "גזר", "רבי", "יהודה"]
def paragraph11 : List String := ["והתנן", "לא", "יקוב", "אדם", "שפופרת", "של", "ביצה", "וימלאנה", "שמן", "ויתננה", "בצד", "הנר", "בשביל", "שתהא", "מנטפת", "ואפי'", "היא", "של", "חרס"]
def paragraph12 : List String := ["ור'", "יהודה", "מתיר", "התם", "משום", "חומרא", "דשבת", "מבדל", "בדילי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev decreeBy (sage : Person) (peopleSeparate : Bool) : Bool := decide (sage = «rabbi-yehudah-b-ilai») && !peopleSeparate
abbrev separates (usually shabbat : Bool) : Bool := usually || shabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 3 = ["גזר", "רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["וכל", "היכא", "דלא", "בדיל", "מיניה", "מי", "גזר", "רבי", "יהודה"]) ∧
    (decreeBy «rabbi-yehudah-b-ilai» (separates false false) = true ∧ decreeBy «rabbi-yehudah-b-ilai» (separates true false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 6 = ["התם", "משום", "חומרא", "דשבת", "מבדל", "בדילי"]) ∧
    (decreeBy «rabbi-yehudah-b-ilai» (separates u true) = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.OilTubeAndTheStringencyOfShabbat
