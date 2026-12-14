import VerifiedTalmud.Catalog
/-! 43b:1–2. A true flag means her father supports her; a false one, that her brothers do after his death. A true flag is the Nehardeans’ ruling reported to Rav Ashi, a false one Rav Ashi’s own, which the passage adopts. -/
namespace Talmud.DaughterSupportedByBrothers
open Catalog

def paragraph1 : List String := ["שפצעה", "בפניה", "אמר", "רב", "זירא", "אמר", "רב", "מתנה", "אמר", "רב", "ואמרי", "לה", "אמר", "רבי", "זירא", "א\"ר", "מתנה", "אמר", "רב", "בת", "הניזונת", "מן", "האחין", "מעשה", "ידיה", "לעצמה", "דכתיב", "(ויקרא", "כה,", "מו)", "והתנחלתם", "אותם", "לבניכם", "אחריכם", "אותם", "לבניכם", "ולא", "בנותיכם", "לבניכם", "מגיד", "שאין", "אדם", "מוריש", "זכות", "בתו", "לבנו"]
def paragraph2 : List String := ["א\"ל", "אבימי", "בר", "פפי", "שקוד", "אמרה", "שקוד", "מנו", "שמואל", "הא", "רב", "אמרה", "אימא", "אף", "שקוד", "אמרה", "אמר", "מר", "בר", "אמימר", "לרב", "אשי", "הכי", "אמרי", "נהרדעי", "הלכתא", "כוותיה", "דרב", "ששת", "רב", "אשי", "אמר", "הלכתא", "כוותיה", "דרב", "והלכתא", "כוותיה", "דרב:"]

def words : List String := paragraph1 ++ paragraph2
abbrev keepsEarnings (fedByFather : Bool) := !fedByFather
def ruledLike (nehardeans : Bool) : Person := if nehardeans then «rav-sheshet» else «rav»

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 4).take 1 = ["זירא"]) else
  if p = «rav-matenah» then decide ((words.drop 7).take 1 = ["מתנה"]) else
  if p = «rav» then decide ((words.drop 8).take 3 = ["אמר", "רב", "ואמרי"]) else
  if p = «abime-b-pappai» then decide ((words.drop 47).take 3 = ["אבימי", "בר", "פפי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 54).take 1 = ["שמואל"]) else
  if p = «rav-ashi» then decide ((words.drop 66).take 2 = ["לרב", "אשי"]) else
  if p = «rav-sheshet» then decide ((words.drop 73).take 2 = ["דרב", "ששת"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «rav» = true ∧
     inPassage «abime-b-pappai» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 19).take 7 = ["בת", "הניזונת", "מן", "האחין", "מעשה", "ידיה", "לעצמה"]) ∧
    (keepsEarnings f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «rav» = true ∧
     inPassage «abime-b-pappai» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 71).take 4 = ["הלכתא", "כוותיה", "דרב", "ששת"]) ∧
    (ruledLike true = «rav-sheshet» ∧ ruledLike false = «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaughterSupportedByBrothers
