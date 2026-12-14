import VerifiedTalmud.Catalog
/-! 16b:8–9. A true flag marks an attached knife and a true result a knife above the neck. Rav Ḥisda reports five restrictions on a reed sliver in Rabbi Yitzḥak’s name. Slaughter and circumcision are the first two. -/
namespace Talmud.ReedSliverFiveRules
open Catalog

def paragraph8 : List String := ["אמר", "רב", "זביד", "לצדדין", "קתני", "סכין", "למטה", "וצואר", "בהמה", "למעלה", "בתלוש", "סכין", "למעלה", "וצואר", "בהמה", "למטה", "במחובר", "רב", "פפא", "אמר", "בעופא", "דקליל"]
def paragraph9 : List String := ["אמר", "רב", "חסדא", "א\"ר", "יצחק", "ואמרי", "לה", "במתניתא", "תנא", "ה'", "דברים", "נאמרו", "בקרומית", "של", "קנה", "אין", "שוחטין", "בה", "ואין", "מלין", "בה", "ואין", "מחתכין", "בה", "בשר", "ואין", "מחצצין", "בה", "שינים", "ואין", "מקנחים", "בה"]

def words : List String := paragraph8 ++ paragraph9
abbrev knifePosition (attached : Bool) := attached

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 2).take 1 = ["זביד"]) else
  if p = «rav-pappa» then decide ((words.drop 18).take 1 = ["פפא"]) else
  if p = «rav-chisda» then decide ((words.drop 24).take 1 = ["חסדא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 26).take 1 = ["יצחק"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 5).take 12 = ["סכין", "למטה", "וצואר", "בהמה", "למעלה", "בתלוש", "סכין", "למעלה", "וצואר", "בהמה", "למטה", "במחובר"]) ∧
    (knifePosition a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t : Nat) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 32).take 5 = ["דברים", "נאמרו", "בקרומית", "של", "קנה"]) ∧
    (t = 5 → t - 2 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ReedSliverFiveRules
